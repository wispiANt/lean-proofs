module
public import Biclique.Menu
public import Biclique.Rows
public import Biclique.Swap

@[expose] public section
namespace Biclique.Sampling
open Finset Equiv Permutation
open scoped Classical

variable {A B K : Type} {W : Finset (A ≃ B)} {R : Finset B}

/-- Forcing a label at x records just the old label. -/
private theorem replace_count (hw : Permutation.Symmetric W R)
    (x : A) (J : Finset B) (U V : Finset (A ≃ B))
    (old : ∀ p ∈ U, p ∈ W ∧ p x ∈ R \ J)
    (keep : ∀ p ∈ U, ∀ b ∈ R, force x b p ∈ W → force x b p ∈ V) :
    U.card * R.card ≤ V.card * (R \ J).card := by
  rw [← card_product,← card_product]
  refine card_le_card_of_injOn (fun z => (force x z.2 z.1,z.1 x)) ?_ ?_
  · rintro ⟨p,b⟩ h
    obtain ⟨hp,hb⟩ := mem_product.mp h
    obtain ⟨hw',hr⟩ := old p hp
    exact mem_product.mpr ⟨keep p hp b hb
      (hw p hw' _ (mem_sdiff.mp hr).1 b hb),hr⟩
  · rintro ⟨p,b⟩ _ ⟨q,c⟩ _ h
    simpa using congrArg (fun z : (A ≃ B) × B => (force x z.2 z.1,z.1 x)) h

noncomputable def avoid (W : Finset (A ≃ B)) (H : Finset A) (J : Finset B) :=
  W.filter fun p => ∀ x ∈ H, p x ∉ J

/-- Sampling two slots without replacement. If the second slot is forced to
take the first label, the first slot receives the old second label. -/
theorem two (hw : Permutation.Symmetric W R)
    (H : Finset A) (J : Finset B) {x y : A}
    (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y)
    (typed : ∀ p ∈ W, p x ∈ R ∧ p y ∈ R) :
    (avoid W H J).card*R.card^2 ≤ W.card*(R \ J).card^2 := by
  let V := W.filter fun p => p x ∉ J
  have one := replace_count hw x J V W (fun p hp => by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact ⟨h,mem_sdiff.mpr ⟨(typed p h).1,e⟩⟩) (fun _ _ _ _ h => h)
  have second : (avoid W H J).card * R.card ≤ V.card * (R \ J).card := by
    refine replace_count hw y J _ _ ?_ ?_
    · intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact ⟨h,mem_sdiff.mpr ⟨(typed p h).2,e y hy⟩⟩
    intro p hp b _ h
    refine mem_filter.mpr ⟨h,?_⟩
    have e := (mem_filter.mp hp).2
    rw [force,trans_apply]
    by_cases eq : p x = b
    · rw [eq,swap_apply_right]
      exact e y hy
    rw [swap_apply_of_ne_of_ne (p.injective.ne ne) eq]
    exact e x hx
  linarith only [Nat.mul_le_mul_right R.card second,Nat.mul_le_mul_right (R \ J).card one]

variable [Fintype B] [Fintype K]

private theorem dense_type (b : B → K) (J : Finset B) (hb : 0 < Fintype.card B) :
    ∃ t : K, let R := univ.filter fun g => b g = t
             0 < R.card ∧ (R \ J).card*Fintype.card B ≤ Jᶜ.card*R.card := by
  let S := univ.image b
  have hS : S.Nonempty := (card_pos.mp (show 0 < (univ : Finset B).card by simpa)).image _
  have count (T : Finset B) : (∑ t ∈ S, (T.filter fun g => b g = t).card) = T.card := by
    rw [sum_card_fiberwise_eq_card_filter T S b,filter_true_of_mem]
    exact fun g _ => mem_image_of_mem _ (mem_univ _)
  by_contra! bad
  have lt : (∑ t ∈ S, Jᶜ.card * (univ.filter fun g => b g = t).card) <
      ∑ t ∈ S, (Jᶜ.filter fun g => b g = t).card * Fintype.card B := by
    apply sum_lt_sum_of_nonempty hS
    intro t ht
    obtain ⟨g,_,rfl⟩ := mem_image.mp ht
    rw [show Jᶜ.filter (fun i => b i = b g) = (univ.filter fun i => b i = b g) \ J by
      ext; simp [and_comm]]
    exact lt_of_not_ge fun h => bad (b g) ⟨card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,h⟩
  rw [← mul_sum,← sum_mul,count,count,card_univ] at lt
  exact lt_irrefl _ lt

variable [Fintype (A ≃ B)]

theorem quadratic (a : A → K) (b : B → K) (H : Finset A)
    (quota : ∀ t, 2 ≤ (H.filter fun x => a x = t).card)
    (hb : 0 < Fintype.card B) (J : Finset B) :
    (avoid (typed a b) H J).card*(Fintype.card B)^2 ≤
      (typed a b).card*Jᶜ.card^2 := by
  obtain ⟨t,hpos,frac⟩ := dense_type b J hb
  let R := univ.filter fun g => b g = t
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (quota t)
  have sym : Permutation.Symmetric (typed a b) R :=
    symmetric_typed a b fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  have h := two sym H J (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne (by
    intro p hp
    have eq := (mem_filter.mp hp).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,(eq x).trans (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,(eq y).trans (mem_filter.mp hy).2⟩⟩)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
  linarith only [Nat.mul_le_mul_right ((Fintype.card B)^2) h,
    Nat.mul_le_mul_left (typed a b).card (Nat.pow_le_pow_left frac 2)]


variable {I Ω : Type} [Fintype I]

/-- The selected permutation for each row. Each permutation occurs either
floor or ceiling many times, even when distinct permutations give equal menus. -/
structure Sample (I : Type) [Fintype I] (U : Finset Ω) where
  draw : I → Ω
  valid : ∀ i, draw i ∈ U
  lower : ∀ T ⊆ U, T.card * (Fintype.card I / U.card) ≤
    (univ.filter fun i => draw i ∈ T).card
  upper : ∀ T ⊆ U, (univ.filter fun i => draw i ∈ T).card ≤
    T.card * (Fintype.card I / U.card + 1)

theorem sample {U : Finset Ω} (hu : U.Nonempty) : Nonempty (Sample I U) := by
  let m := Fintype.card I / U.card
  let d := Fintype.card I % U.card
  have hd : d < U.card := Nat.mod_lt _ (card_pos.mpr hu)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥U by simpa using hd.le)
  let e : (↥U × Fin m) ⊕ Fin d ≃ I := Fintype.equivOfCardEq (by
    simpa [m,d] using Nat.div_add_mod (Fintype.card I) U.card)
  let g : (↥U × Fin m) ⊕ Fin d → ↥U := Sum.elim Prod.fst f
  let draw := fun i => (g (e.symm i)).val
  refine ⟨draw,fun i => (g _).property,?_,?_⟩
  · intro T hT
    let h : ↥T × Fin m → I := fun z => e (.inl (⟨z.1.val,hT z.1.property⟩,z.2))
    have inj : Function.Injective h := by
      rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩
      simp [h]
    have le : (univ : Finset (↥T × Fin m)).card ≤
        (univ.filter fun i => draw i ∈ T).card := by
      apply card_le_card_of_injOn h _ inj.injOn
      intro z _
      simp [draw,h,g]
    simpa [m] using le
  · intro T _
    let tag : (↥U × Fin m) ⊕ Fin d → Option (Fin m) :=
      Sum.elim (fun z => some z.2) (fun _ => none)
    have inj : Function.Injective (fun i => (draw i,tag (e.symm i))) := by
      intro i j h
      apply e.symm.injective
      dsimp only [draw] at h
      generalize e.symm i = x at *
      generalize e.symm j = y at *
      rcases x with ⟨a,b⟩|a <;> rcases y with ⟨c,d⟩|c <;>
        simp [g,tag,f.injective.eq_iff] at h ⊢ <;> assumption
    have le : (univ.filter fun i => draw i ∈ T).card ≤
        (T ×ˢ (univ : Finset (Option (Fin m)))).card := by
      apply card_le_card_of_injOn _ _ inj.injOn
      intro i hi
      exact mem_product.mpr ⟨(mem_filter.mp hi).2,mem_univ _⟩
    simpa [m] using le
variable {r s k : ℕ}

omit [Fintype B] [Fintype (A ≃ B)] in
theorem frequency (S : Sample I W) (H : Finset A) (g : B)
    (hg : g ∈ R) (sym : Permutation.Symmetric W R)
    (quota : ∀ p ∈ W, R.card ≤ 2*r*(R.filter fun h => p.symm h ∈ H).card)
    (pos : W.Nonempty) :
    Fintype.card I ≤ 2*r*(univ.filter fun i => g ∈ H.image (S.draw i)).card + W.card := by
  have h := hit_lower sym H g hg quota
  have l := S.lower (hit W H g) (filter_subset _ _)
  have eq : (univ.filter fun i => S.draw i ∈ hit W H g) =
      univ.filter fun i => g ∈ H.image (S.draw i) := by
    ext i
    simp [hit,S.valid,← Equiv.eq_symm_apply]
  rw [eq] at l
  linarith only [Nat.mul_le_mul_right (Fintype.card I / W.card) h,
    Nat.mul_le_mul_left (2*r) l,Nat.div_add_mod (Fintype.card I) W.card,
    Nat.mod_lt (Fintype.card I) (card_pos.mpr pos)]

theorem avoidance (a : A → K) (b : B → K) (H : Finset A)
    (quota : ∀ t, 2 ≤ (H.filter fun x => a x = t).card)
    (hb : 0 < Fintype.card B) (J : Finset B) (S : Sample I (typed a b)) :
    (univ.filter fun i => Disjoint (H.image (S.draw i)) J).card*(Fintype.card B)^2 ≤
      Fintype.card I*Jᶜ.card^2 + (typed a b).card*(Fintype.card B)^2 := by
  have q := quadratic a b H quota hb J
  have l := S.upper (avoid (typed a b) H J) (filter_subset _ _)
  have eq : (univ.filter fun i => S.draw i ∈ avoid (typed a b) H J) =
      univ.filter fun i => Disjoint (H.image (S.draw i)) J := by
    ext i
    simp [avoid,S.valid,disjoint_left]
  rw [eq] at l
  have h := Nat.mul_div_le (Fintype.card I) (typed a b).card
  have sub : (avoid (typed a b) H J).card ≤ (typed a b).card :=
    card_le_card (filter_subset _ _)
  linarith only [Nat.mul_le_mul_right ((Fintype.card B)^2) l,
    Nat.mul_le_mul_right ((Fintype.card B)^2) sub,
    Nat.mul_le_mul_right (Fintype.card I / (typed a b).card) q,
    Nat.mul_le_mul_right (Jᶜ.card^2) h]

omit [Fintype K] in
theorem slot_count (a : A → K) (b : B → K) (H : Finset A)
    (p : A ≃ B) (hp : p ∈ typed a b) (t : K) :
    ((univ.filter fun g => b g = t).filter fun g => p.symm g ∈ H).card =
      (H.filter fun x => a x = t).card := by
  have h := (mem_filter.mp hp).2
  symm
  refine card_bij (fun x _ => p x) ?_ (fun _ _ _ _ e => p.injective e) ?_
  · intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    simp [hx,h,eq]
  · intro g hg
    obtain ⟨hg,hh⟩ := mem_filter.mp hg
    refine ⟨p.symm g,mem_filter.mpr ⟨hh,?_⟩,p.apply_symm_apply g⟩
    rw [← h,p.apply_symm_apply]
    exact (mem_filter.mp hg).2

omit [Fintype K] in
theorem sampled_frequency (a : A → K) (b : B → K) (H : Finset A)
    (quota : ∀ t, (univ.filter fun g => b g = t).card ≤
      2*r*(H.filter fun x => a x = t).card)
    (pos : (typed a b).Nonempty) (S : Sample I (typed a b)) (g : B)
    (large : 3*k + 4*s*(typed a b).card ≤ 4*s*Fintype.card I) :
    3*k ≤ 8*r*s*(univ.filter fun i => g ∈ H.image (S.draw i)).card := by
  let R := univ.filter fun g' => b g' = b g
  have sym : Permutation.Symmetric (typed a b) R :=
    symmetric_typed a b fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  have le := frequency (r := r) S H g (mem_filter.mpr ⟨mem_univ _,rfl⟩ : g ∈ R)
    sym (fun p hp => by rw [slot_count a b H p hp]; exact quota (b g)) pos
  linarith only [large,Nat.mul_le_mul_left (4*s) le]

variable {V : Type} [Fintype V]

/-- Sum the avoidance error over boards using the partition by site. -/

theorem aggregate (site : I → V) (labels : I → Finset B)
    {G : ℕ} (J : Finset B)
    (localBound : ∀ v, (univ.filter fun i => site i = v ∧ Disjoint (labels i) J).card *
        (Fintype.card B)^2 ≤
      (univ.filter fun i => site i = v).card * Jᶜ.card^2 + G*(Fintype.card B)^2) :
    (univ.filter fun i => Disjoint (labels i) J).card * (Fintype.card B)^2 ≤
      Fintype.card I * Jᶜ.card^2 + Fintype.card V*G*(Fintype.card B)^2 := by
  let T := univ.filter fun i => Disjoint (labels i) J
  have part (P : Finset I) : ∑ v, (P.filter fun i => site i = v).card = P.card := by
    rw [sum_card_fiberwise_eq_card_filter P univ site]
    simp
  have bound (v : V) (_ : v ∈ univ) :
      (T.filter fun i => site i = v).card * (Fintype.card B)^2 ≤
      (univ.filter fun i => site i = v).card * Jᶜ.card^2 + G*(Fintype.card B)^2 := by
    simpa [T,filter_filter,and_comm] using localBound v
  have h := sum_le_sum bound
  rw [sum_add_distrib,← sum_mul,← sum_mul,part,part,sum_const,card_univ,card_univ,
    smul_eq_mul,← mul_assoc] at h
  exact h

variable {C : Type} [Fintype C]

noncomputable def board (site : I → V) (v : V) :=
  univ.filter fun i => site i = v

omit [Fintype V] in
theorem board_count (site : I → V) (v : V) (P : I → Prop) [DecidablePred P] :
    (univ.filter fun i => site i = v ∧ P i).card =
      (univ.filter fun i : ↥(board site v) => P i.val).card := by
  symm
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i.property).2,(mem_filter.mp hi).2⟩
  intro i hi
  obtain ⟨h,hv,hp⟩ := mem_filter.mp hi
  exact ⟨⟨i,mem_filter.mpr ⟨h,hv⟩⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

variable {site : I → V} {a : A → K} {b : B → K}
  {H : V → Finset A} {labels : I → Finset B}

theorem global_avoidance (S : ∀ v, Sample ↥(board site v) (typed a b))
    (realize : ∀ v, ∀ i : ↥(board site v), labels i.val = (H v).image ((S v).draw i))
    (quota : ∀ v t, 2 ≤ ((H v).filter fun x => a x = t).card)
    (hb : 0 < Fintype.card B) (J : Finset B) :
    (univ.filter fun i => Disjoint (labels i) J).card * (Fintype.card B)^2 ≤
      Fintype.card I * Jᶜ.card^2 +
        Fintype.card V*(typed a b).card*(Fintype.card B)^2 := by
  apply aggregate site
  intro v
  rw [board_count site v (fun i => Disjoint (labels i) J)]
  have h := avoidance a b (H v) (quota v) hb J (S v)
  simp_rw [realize v]
  rw [Fintype.card_coe] at h
  exact h

omit [Fintype K] in
omit [Fintype V] in
theorem global_frequency (S : ∀ v, Sample ↥(board site v) (typed a b))
    (realize : ∀ v, ∀ i : ↥(board site v), labels i.val = (H v).image ((S v).draw i))
    (quota : ∀ v t, (univ.filter fun g => b g = t).card ≤
      2*r*((H v).filter fun x => a x = t).card)
    (pos : (typed a b).Nonempty) (v : V) (g : B)
    (large : 3*k + 4*s*(typed a b).card ≤ 4*s*(board site v).card) :
    3*k ≤ 8*r*s*((board site v).filter fun i => g ∈ labels i).card := by
  have h := sampled_frequency a b (H v) (quota v) pos (S v) g
    (s := s) (k := k) (by simpa using large)
  unfold board
  rw [filter_filter,board_count site v (fun i => g ∈ labels i)]
  simp_rw [realize v]
  exact h

noncomputable def colors (g : C → B) (labels : I → Finset B) (i : I) :=
  univ.filter fun c => g c ∈ labels i

/-- Convert the sampled permutation bounds to the hypotheses of the finite
right Hall argument. Group sizes, row sizes and type quotas are deterministic. -/
theorem distribution (S : ∀ v, Sample ↥(board site v) (typed a b))
    (realize : ∀ v, ∀ i : ↥(board site v), labels i.val = (H v).image ((S v).draw i))
    (quota : ∀ v t, 2 ≤ ((H v).filter fun x => a x = t).card)
    (hb : 0 < Fintype.card B) (g : C → B) (hg : Function.Surjective g)
    (rows : Fintype.card I = k) (hc : Fintype.card C = k)
    (size : ∀ j, (univ.filter fun c => g c = j).card * Fintype.card B ≤ k+3*Fintype.card B)
    (width : ∀ i, 5*k ≤ 6*r*(colors g labels i).card)
    (hr : 0 < r) (hs : 0 < s)
    (large : 256*r*r*s*(1 + Fintype.card V*(typed a b).card +
      Fintype.card B*(3+1024*r*r*s)) ≤ k) :
    ∃ E m, Rows.Distribution g (colors g labels) k (Fintype.card B) r s E m := by
  obtain ⟨E,m,err,small,rounding,cutoff⟩ := Rows.parameters hr hs large
  refine ⟨E,m,rows,hc,rfl,hb,small,rounding,cutoff,size,width,?_,?_⟩
  · intro i c hc d hd
    exact mem_filter.mpr ⟨mem_univ _,hd.symm ▸ (mem_filter.mp hc).2⟩
  intro J
  have h := global_avoidance S realize quota hb J
  rw [rows] at h
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (h.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ err) _))
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
  intro j hj hj'
  obtain ⟨c,rfl⟩ := hg j
  exact (mem_filter.mp hi).2 ⟨c,mem_filter.mpr ⟨mem_univ _,hj⟩,hj'⟩

end Biclique.Sampling
