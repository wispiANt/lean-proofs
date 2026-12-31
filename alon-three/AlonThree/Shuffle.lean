module

public import AlonThree.Menu
public import AlonThree.FrameRisk
public import Transversals.Slots

@[expose] public section

/-! # Uniform shuffling of a child presentation

One shuffle acts on the four lists (one slot list and three color lists).
The split is chosen pointwise so the layout of one unit never depends on
the permutations of any other unit.
-/

namespace AlonThree.Descent
open Finset MaximumTransversals.Prob MaximumTransversals.Shuffles
open scoped Classical
noncomputable section

variable {S C K X I V : Type} {D : ℕ}

abbrev Shuffle (D : ℕ) (color : X → Fin 3) :=
  ↥(group (Slots.tag (P := Fin D) color))

variable (geo : Slots.Geo S C K (Fin 3)) (color : X → Fin 3)

theorem split_one (π : Shuffle D color) :
    ∃ (f : Equiv.Perm (Fin D)) (g : Equiv.Perm X),
      (∀ i, π.val (.inl i) = .inl (f i)) ∧
      (∀ x, π.val (.inr x) = .inr (g x)) ∧ ∀ x, color (g x) = color x := by
  obtain ⟨f,g,h1,h2,h3⟩ := Slots.split_shuffle (fun _ _ : Unit => π)
  exact ⟨f () (), g () (), h1 () (), h2 () (), h3 () ()⟩

def shuffleLayout (π : S → C → Shuffle D color) : Placement.Layout S C K X (Fin D) where
  geo := geo
  color := color
  slot σ c := (split_one color (π σ c)).choose
  perm σ c := (split_one color (π σ c)).choose_spec.choose
  preserve σ c := (split_one color (π σ c)).choose_spec.choose_spec.2.2

variable [Fintype X] [DecidableEq X]
  (child : Frame X (Fin D) V) (spl : X → I) (s L k : ℕ)
  (E : Finset (K × X)) (lost : Finset (C × Fin D)) (σ : S) (c : C)
  (f : Fin 3 → Finset I)

def rawLoss : Finset (Fin D ⊕ X) :=
  univ.filter fun z => Sum.elim (fun i => (c,i) ∈ lost)
    (fun x => (geo.lift σ (color x) c, x) ∈ E ∨ spl x ∈ f (color x)) z

def childFail (U : Finset (Fin D ⊕ X)) : Prop :=
  ¬ child.Success s L k (univ.filter fun x => Sum.inr x ∈ U)
    (univ.filter fun i => Sum.inl i ∈ U)

def shuffleBad : Finset (Shuffle D color) :=
  univ.filter fun π => childFail child s L k
    (discard (Slots.tag color) (rawLoss geo color spl E lost σ c f) π)

theorem mem_shuffleBad (π : S → C → Shuffle D color) :
    π σ c ∈ shuffleBad geo color child spl s L k E lost σ c f ↔
      ¬ child.Success s L k (presented (shuffleLayout geo color π) spl E σ c f)
        (selectedLoss (shuffleLayout geo color π) lost σ c) := by
  let a := shuffleLayout geo color π
  have hs (i) : (π σ c).val (.inl i) = .inl (a.slot σ c i) :=
    (split_one color (π σ c)).choose_spec.choose_spec.1 i
  have hx (x) : (π σ c).val (.inr x) = .inr (a.perm σ c x) :=
    (split_one color (π σ c)).choose_spec.choose_spec.2.1 x
  let U := discard (Slots.tag color) (rawLoss geo color spl E lost σ c f) (π σ c)
  have eqx : (univ.filter fun x => Sum.inr x ∈ U) = presented a spl E σ c f := by
    ext x
    have e : color (a.perm σ c x) = color x := a.preserve σ c x
    simp only [U, mem_filter, mem_discard, hx, presented, rawLoss, Sum.elim_inr,
      e, mem_univ, true_and]
    rfl
  have eqs : (univ.filter fun i => Sum.inl i ∈ U) = selectedLoss a lost σ c := by
    ext i
    simp only [U, mem_filter, mem_discard, hs, selectedLoss, rawLoss, Sum.elim_inl,
      mem_univ, true_and]
  rw [shuffleBad, mem_filter, and_iff_right (mem_univ _), childFail, eqx, eqs]

/-- The upper-set masses determine the distribution on finite outcomes.
Descending induction subtracts all strict supersets from each cover event. -/
theorem cover_unique {A Ω : Type} [Fintype A] [PartialOrder A] [DecidableEq A] [DecidableLE A] [Fintype Ω]
    (w : Ω → ℝ) (U V : Ω → A)
    (cov : ∀ a, (∑ i with a ≤ U i, w i) = ∑ i with a ≤ V i, w i)
    (bad : A → Prop) :
    (∑ i with bad (U i), w i) = ∑ i with bad (V i), w i := by
  let mass (Y : Ω → A) (a : A) := ∑ i with Y i = a, w i
  have law (Y : Ω → A) (P : A → Prop) [DecidablePred P] :
      (∑ i with P (Y i), w i) = ∑ a with P a, mass Y a := by
    unfold mass
    rw [sum_fiberwise_eq_sum_filter]
    simp
  have point (a : A) : mass U a = mass V a := by
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      let T := univ.filter fun b => a ≤ b
      have ha : a ∈ T := by simp [T]
      have sum : ∑ b ∈ T, mass U b = ∑ b ∈ T, mass V b :=
        (law U (a ≤ ·)).symm.trans ((cov a).trans (law V (a ≤ ·)))
      have rest : ∑ b ∈ T.erase a, mass U b = ∑ b ∈ T.erase a, mass V b := by
        refine sum_congr rfl fun b hb => ih b ?_
        obtain ⟨ne, mem⟩ := mem_erase.mp hb
        exact lt_of_le_of_ne (mem_filter.mp mem).2 (Ne.symm ne)
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ (mass V) ha, rest] at sum
      exact add_right_cancel sum
  rw [law U bad, law V bad]
  exact sum_congr rfl fun _ _ => point _

variable {p q : ℝ} (T : MixedTrial X (Fin D) p q)

def trialLoss (w : T.Ω) := (T.slots w).disjSum (T.sites w)

theorem shuffle_invariant (π : Shuffle D color) :
    (∑ w with childFail child s L k (discard (Slots.tag color) (trialLoss T w) π), T.w w) =
      ∑ w with ¬child.Success s L k (T.sites w) (T.slots w), T.w w := by
  obtain ⟨u,v,h1,h2,_⟩ := split_one color π
  let U (w : T.Ω) :=
    (univ.filter fun x => v x ∈ T.sites w, univ.filter fun i => u i ∈ T.slots w)
  let Z (w : T.Ω) := (T.sites w, T.slots w)
  let Bad (a : Finset X × Finset (Fin D)) := ¬child.Success s L k a.1 a.2
  have eq (w : T.Ω) :
      childFail child s L k (discard (Slots.tag color) (trialLoss T w) π) ↔ Bad (U w) := by
    simp [childFail, Bad, U, trialLoss, h1, h2]
  have cov (a : Finset X × Finset (Fin D)) :
      (∑ i with a ≤ U i, T.w i) = ∑ i with a ≤ Z i, T.w i := by
    have pull {Y : Type} [Fintype Y] [DecidableEq Y] (e : Equiv.Perm Y) (A B : Finset Y) :
        A ⊆ (univ.filter fun x => e x ∈ B) ↔ A.map e.toEmbedding ⊆ B := by
      constructor
      · intro h y hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact (mem_filter.mp (h hx)).2
      · exact fun h x hx => mem_filter.mpr ⟨mem_univ _,h (mem_map.mpr ⟨x,hx,rfl⟩)⟩
    have he : (univ.filter fun i => a ≤ U i) = (univ.filter fun i =>
        a.1.map v.toEmbedding ⊆ T.sites i ∧ a.2.map u.toEmbedding ⊆ T.slots i) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact and_congr (pull v _ _) (pull u _ _)
    rw [he,T.cover,card_map,card_map]
    exact (T.cover a.1 a.2).symm
  have hf : (univ.filter fun w => childFail child s L k
      (discard (Slots.tag color) (trialLoss T w) π)) = (univ.filter fun w => Bad (U w)) :=
    filter_congr fun w _ => eq w
  rw [hf]
  refine Eq.trans ?_ ((cover_unique T.w U Z cov Bad).trans ?_)
  · exact sum_congr (by ext; simp only [mem_filter, Bad]) (fun _ _ => rfl)
  · exact sum_congr (by ext; simp only [mem_filter, Bad, Z]) (fun _ _ => rfl)

private theorem load_eq_slice {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
    (name : A → J) (M : Finset A) (j : J) : load name M j = (slice name M j).card := by
  symm
  apply card_bij (fun x _ => x.val)
  · exact fun x hx => mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,x.property⟩,(mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨h,m⟩ := mem_inter.mp hx
    exact ⟨⟨x,(mem_filter.mp h).2⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

/-- Domination list by list permits a fixed relabeling before shuffling. -/
theorem load_compare {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
    (name : A → J) (M N : Finset A) (h : ∀ j, load name M j ≤ load name N j)
    (bad : Finset A → Prop) (inc : ∀ U V, U ⊆ V → bad U → bad V) :
    chance (fun π : group name => bad (discard name M π)) ≤
    chance (fun π : group name => bad (discard name N π)) := by
  have pick (j : J) : ∃ e : Equiv.Perm {x // name x = j},
      ∀ a ∈ slice name M j, e a ∈ slice name N j := by
    have le := h j
    rw [load_eq_slice,load_eq_slice] at le
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq le
    let e : (slice name M j) ≃ Y := Fintype.equivOfCardEq (by simpa using sz.symm)
    exact ⟨e.extendSubtype, fun a ha => sub (e.extendSubtype_mem a ha)⟩
  choose e he using pick
  let ρ := (byList name).symm e
  have send (a : A) (ha : a ∈ M) : ρ.val a ∈ N :=
    (mem_filter.mp (he (name a) ⟨a,rfl⟩ (mem_filter.mpr ⟨mem_univ _,ha⟩))).2
  rw [← MaximumTransversals.Prob.perm (Equiv.mulLeft ρ)
    (fun π : group name => bad (discard name N π))]
  apply MaximumTransversals.Prob.mono
  intro π
  exact inc _ _ (fun a ha => mem_discard.mpr (send _ (mem_discard.mp ha)))
variable [Fintype V]

theorem childFail_mono (U W : Finset (Fin D ⊕ X)) (sub : U ⊆ W)
    (hu : childFail child s L k U) : childFail child s L k W := by
  intro hw
  apply hu
  exact Frame.Success.shrink hw
    (fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩)

omit [Fintype V] in
/-- Averaging a uniformly relabeled trial leaves the child failure mass unchanged. -/
theorem shuffle_average :
    (∑ w, T.w w * chance (fun π : Shuffle D color =>
      childFail child s L k (discard (Slots.tag color) (trialLoss T w) π))) =
      ∑ w with ¬child.Success s L k (T.sites w) (T.slots w), T.w w := by

  let R := ∑ w with ¬child.Success s L k (T.sites w) (T.slots w), T.w w
  have avg (π : Shuffle D color) :
      ∑ w, T.w w * flag (childFail child s L k
        (discard (Slots.tag color) (trialLoss T w) π)) = R := by
    unfold R
    rw [← shuffle_invariant color child s L k T π, sum_filter]
    apply sum_congr rfl
    intro w _
    unfold flag
    split <;> simp
  simp_rw [chance, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [avg]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, inv_mul_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

/-- A chosen physical presentation has failure probability at most twice the
child failure mass when at least half the trial weight dominates its counts.
The conclusion is in the form required by Amplify.gain. -/
theorem shuffle_bound {ε : ℝ}
    (small : (∑ w with ¬child.Success s L k (T.sites w) (T.slots w), T.w w) ≤ ε)
    (dom : Finset T.Ω) (large : 1/2 ≤ ∑ w ∈ dom, T.w w)
    (counts : ∀ w ∈ dom, ∀ j,
      load (Slots.tag color) (rawLoss geo color spl E lost σ c f) j ≤
        load (Slots.tag color) (trialLoss T w) j) :
    ∑ _π ∈ shuffleBad geo color child spl s L k E lost σ c f,
      (1:ℝ) / Fintype.card (Shuffle D color) ≤ 2 * ε := by
  let risk (U : Finset (Fin D ⊕ X)) := chance (fun π : Shuffle D color =>
    childFail child s L k (discard (Slots.tag color) U π))
  let M := rawLoss geo color spl E lost σ c f
  have nn (U) : 0 ≤ risk U := MaximumTransversals.Prob.nonneg _
  have le : (1/2 : ℝ) * risk M ≤ ε := calc
    _ ≤ (∑ w ∈ dom, T.w w) * risk M := mul_le_mul_of_nonneg_right large (nn M)
    _ = ∑ w ∈ dom, T.w w * risk M := sum_mul _ _ _
    _ ≤ ∑ w ∈ dom, T.w w * risk (trialLoss T w) := by
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_left (load_compare _ M _ (counts w hw)
        (childFail child s L k) (childFail_mono child s L k)) (T.nonneg w)
    _ ≤ ∑ w, T.w w * risk (trialLoss T w) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun w _ _ => mul_nonneg (T.nonneg _) (nn _)
    _ ≤ ε := (shuffle_average color child s L k T).trans_le small
  have eq : (∑ _π ∈ shuffleBad geo color child spl s L k E lost σ c f,
      (1:ℝ) / Fintype.card (Shuffle D color)) = risk M := by
    unfold risk
    rw [chance_card, sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  rw [eq]
  linarith

end
end AlonThree.Descent
