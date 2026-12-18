module

public import NearHalf.Stability

@[expose] public section

/-! Exact containment for four or more copies via a coupling of three tails. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n r t a m : ℕ} {p : ℝ} {C X : PointSet n} {F : Family n}

theorem triple_bound (hp : 0 < p) (hu : p ≤ 11/20) (D : PointSet n)
    (f g h : PointSet n → ℝ)
    (bad : ∀ X ⊆ D, ∀ Y ⊆ D, ∀ Z ⊆ D, X ∩ Y ∩ Z = ∅ → 1 ≤ f X + g Y + h Z) :
    1 ≤ avg p D f + avg p D g + avg p D h := by
  induction D using Finset.induction_on generalizing f g h with
  | empty => simpa [avg] using bad ∅ Subset.rfl ∅ Subset.rfl ∅ Subset.rfl (by simp)
  | @insert x D hx ih =>
    have sub := subset_insert x D
    have h₀ := ih f g h fun X u Y v Z w d =>
      bad X (u.trans sub) Y (v.trans sub) Z (w.trans sub) d
    have h₁ := ih f (fun Y => g (insert x Y)) (fun Z => h (insert x Z)) (by
      intro X u Y v Z w d
      apply bad X (u.trans sub) _ (insert_subset_insert x v) _ (insert_subset_insert x w)
      ext z
      by_cases e : z = x
      · simp [e,notMem_mono u hx]
      simpa [e] using (show z ∈ X ∩ Y ∩ Z ↔ z ∈ (∅ : PointSet n) by rw [d]))
    have h₂ := ih (fun X => f (insert x X)) g (fun Z => h (insert x Z)) (by
      intro X u Y v Z w d
      apply bad _ (insert_subset_insert x u) Y (v.trans sub) _ (insert_subset_insert x w)
      ext z
      by_cases e : z = x
      · simp [e,notMem_mono v hx]
      simpa [e] using (show z ∈ X ∩ Y ∩ Z ↔ z ∈ (∅ : PointSet n) by rw [d]))
    have h₃ := ih (fun X => f (insert x X)) (fun Y => g (insert x Y)) h (by
      intro X u Y v Z w d
      apply bad _ (insert_subset_insert x u) _ (insert_subset_insert x v) Z (w.trans sub)
      ext z
      by_cases e : z = x
      · simp [e,notMem_mono w hx]
      simpa [e] using (show z ∈ X ∩ Y ∩ Z ↔ z ∈ (∅ : PointSet n) by rw [d]))
    rw [split p hx,split p hx,split p hx]
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2-3*p by linarith),
      mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le,
      mul_le_mul_of_nonneg_left h₃ hp.le]

/-- Adapted from Strong.Cube.force with a lower bound for both bit weights. -/
theorem force (hl : 9/20 ≤ p) (hu : p ≤ 11/20) (C D U : PointSet n)
    (hd : Disjoint C D) (hs : U ⊆ C) (f : PointSet n → ℝ) (hf : ∀ X, 0 ≤ f X) :
    (9/20:ℝ)^C.card * avg p D (fun X => f (U ∪ X)) ≤ avg p (C ∪ D) f := by
  have hp : 0 < p := by linarith
  induction C using Finset.induction_on generalizing U f with
  | empty =>
    have : U = ∅ := by simpa using hs
    simp [this]
  | @insert x C hx ih =>
    obtain ⟨hxD,hcd⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hx,pow_succ',mul_assoc,insert_union,
      split p (show x ∉ C ∪ D by simp [hx,hxD])]
    by_cases e : x ∈ U
    · have h := ih (U.erase x) hcd (by
        intro y hy
        exact (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1)
        (fun X => f (insert x X)) (fun X => hf _)
      simp only [← insert_union,insert_erase e] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right hl (positive_avg hp hu _ (fun X => hf _))).trans
          (le_add_of_nonneg_left (mul_nonneg (by linarith) (positive_avg hp hu _ hf))))
    have h := ih U hcd (by
      intro y hy
      exact (mem_insert.mp (hs hy)).resolve_left (by rintro rfl; contradiction)) f hf
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 9/20 ≤ 1-p) (positive_avg hp hu _ hf)).trans
        (le_add_of_nonneg_right (mul_nonneg hp.le (positive_avg hp hu _ (fun X => hf _)))))

def Allowed (C : PointSet n) (a : ℕ) (U : PointSet n) :=
  U ⊆ C ∧ (C \ U).card ≤ a

theorem spend {z : ℕ} (hz : 1 ≤ z)
    (every : ∀ U, Allowed C a U → z ≤ (X ∩ U).card) :
    z+a ≤ (X ∩ C).card := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (min_le_right a (X ∩ C).card)
  have h : Allowed C a (C \ S) := by
    refine ⟨sdiff_subset,le_trans (card_le_card ?_) (he.le.trans (min_le_left _ _))⟩
    intro i hi
    by_contra no
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,no⟩)
  have h' := every _ h
  rw [show X ∩ (C \ S) = (X ∩ C) \ S by ext; simp; tauto,
    card_sdiff_of_subset hs,he] at h'
  omega

def Meet (t m : ℕ) (F : Family n) (X : PointSet n) :=
  ∀ Y : Fin m → PointSet n, (∀ i, Y i ∈ F) →
    t ≤ (X.filter fun z => ∀ i, z ∈ Y i).card

theorem meet_step (h : Meet t (m+1) F X) {Z : PointSet n} (hz : Z ∈ F) :
    Meet t m F (X ∩ Z) := by
  intro Y hy
  apply le_trans (h (Fin.cons Z Y) (by
    intro i; cases i using Fin.cases <;> simp [hz,hy]))
  apply card_le_card
  intro z hz'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz'
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨h₁,by simpa using h₂ 0⟩,
    fun i => by simpa using h₂ i.succ⟩

theorem meet_zero (h : Meet t 0 F X) : t ≤ X.card :=
  (h Fin.elim0 (fun i => Fin.elim0 i)).trans (card_le_card (filter_subset _ _))

theorem triple_realize (hl : 9/20 ≤ p) (hu : p ≤ 11/20)
    (close : 3 * distMass p F (omissions C a) < (9/20:ℝ)^C.card)
    {U V W : PointSet n} (u : Allowed C a U) (v : Allowed C a V) (w : Allowed C a W) :
    ∃ R ⊆ Cᶜ, ∃ S ⊆ Cᶜ, ∃ T ⊆ Cᶜ, R ∩ S ∩ T = ∅ ∧
      U ∪ R ∈ F ∧ V ∪ S ∈ F ∧ W ∪ T ∈ F := by
  have hp : 0 < p := by linarith
  let f := fun X => |ind F X - ind (omissions C a) X|
  have cost (B) (h : Allowed C a B) :
      (9/20:ℝ)^C.card * avg p Cᶜ (fun Y => f (B ∪ Y)) ≤ distMass p F (omissions C a) := by
    have e := force hl hu C Cᶜ B disjoint_compl_right h.1 f (fun _ => abs_nonneg _)
    rw [show C ∪ Cᶜ = univ by ext; simp] at e
    exact e
  have miss (B) (h : Allowed C a B) (Y) (no : B ∪ Y ∉ F) : f (B ∪ Y) = 1 := by
    have he : B ∪ Y ∈ omissions C a := by
      refine mem_filter.mpr ⟨mem_univ _,le_trans (card_le_card ?_) h.2⟩
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_sdiff.mp hz).2 (mem_union.mpr (.inl e))⟩
    simp [f,ind,he,no]
  by_contra no
  have bound := triple_bound hp hu Cᶜ (fun Y => f (U ∪ Y)) (fun Y => f (V ∪ Y))
    (fun Y => f (W ∪ Y)) (by
      intro R hR S hS T hT he
      have nn (X) : 0 ≤ f X := abs_nonneg _
      by_cases hr : U ∪ R ∈ F
      · by_cases hs : V ∪ S ∈ F
        · have ht : W ∪ T ∉ F := fun ht => no ⟨R,hR,S,hS,T,hT,he,hr,hs,ht⟩
          linarith [miss _ w T ht,nn (U ∪ R),nn (V ∪ S)]
        linarith [miss _ v S hs,nn (U ∪ R),nn (W ∪ T)]
      linarith [miss _ u R hr,nn (V ∪ S),nn (W ∪ T)])
  linarith only [cost U u,cost V v,cost W w,close,
    mul_le_mul_of_nonneg_left bound (show 0 ≤ (9/20:ℝ)^C.card by positivity)]

theorem spend_any {z : ℕ} (hz : 1 ≤ z)
    (every : ∀ U, Allowed C a U → z ≤ (X ∩ U).card) :
    z+a ≤ X.card := (spend hz every).trans (card_le_card inter_subset_left)

theorem meet_cost (hl : 9/20 ≤ p) (hu : p ≤ 11/20)
    (close : 3 * distMass p F (omissions C a) < (9/20:ℝ)^C.card)
    (ht : 1 ≤ t) (hm : 3 ≤ m) (h : Meet t m F X) :
    t+m*a ≤ (X ∩ C).card := by
  induction m,hm using Nat.le_induction generalizing X with
  | base =>
    rw [show t+3*a = t+a+a+a by omega]
    apply spend (by omega)
    intro U u
    apply spend_any (C := C) (by omega)
    intro V v
    apply spend_any (C := C) ht
    intro W w
    obtain ⟨R,hR,S,hS,T,hT,he,h₁,h₂,h₃⟩ := triple_realize hl hu close u v w
    apply (meet_zero (meet_step (meet_step (meet_step h h₁) h₂) h₃)).trans
    apply card_le_card
    intro z hz
    by_cases hc : z ∈ C
    · have nr : z ∉ R := fun e => mem_compl.mp (hR e) hc
      have ns : z ∉ S := fun e => mem_compl.mp (hS e) hc
      have nt : z ∉ T := fun e => mem_compl.mp (hT e) hc
      simpa [nr,ns,nt] using hz
    have no : z ∉ R ∩ S ∩ T := by rw [he]; simp
    have nu : z ∉ U := fun e => hc (u.1 e)
    have nv : z ∉ V := fun e => hc (v.1 e)
    have nw : z ∉ W := fun e => hc (w.1 e)
    simp only [mem_inter,mem_union,nu,nv,nw,false_or] at hz
    exact (no (mem_inter.mpr ⟨mem_inter.mpr ⟨hz.1.1.2,hz.1.2⟩,hz.2⟩)).elim
  | succ m hm ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply spend (by omega)
    intro U u
    obtain ⟨R,hR,_,_,_,_,_,hy,_⟩ := triple_realize hl hu close u u u
    apply (ih (meet_step h hy)).trans
    apply card_le_card
    intro z hz
    obtain ⟨hz,hc⟩ := mem_inter.mp hz
    have nr : z ∉ R := fun e => mem_compl.mp (hR e) hc
    simpa [nr] using hz

theorem containment (hr : 4 ≤ r) (ht : 1 ≤ t) (hl : 9/20 ≤ p) (hu : p ≤ 11/20)
    (hc : C.card = t+r*a) (h : Intersecting r t F)
    (close : 3 * distMass p F (omissions C a) < (9/20:ℝ)^C.card) :
    F ⊆ omissions C a := by
  cases r with
  | zero => omega
  | succ m =>
    intro X hx
    have meet : Meet t (m+1) F univ := h
    have low := meet_cost hl hu close ht (by omega : 3 ≤ m) (meet_step meet hx)
    rw [univ_inter,inter_comm] at low
    rw [Nat.succ_mul] at hc
    have := card_sdiff_add_card_inter C X
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩

end NearHalf
