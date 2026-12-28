module

public import Ordinary
public import TraceCost

@[expose] public section

open Set MeasureTheory Filter Topology TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours

-- Right derivative at the cutoff, adapted from Slopes.lean.
lemma excess_deriv {u : ℝ → ℝ} {v d : ℝ} (hu : HasDerivWithinAt u d (Ioi v) v)
    (ha : ∀ᶠ b in 𝓝[>] v, u b ≤ u v) (z : ℝ) :
    HasDerivWithinAt (fun b => max 0 (u b-z)) (if z < u v then d else 0) (Ioi v) v := by
  split
  next h =>
    refine (hu.sub_const z).congr_of_eventuallyEq ?_ (max_eq_right (sub_nonneg.mpr h.le))
    filter_upwards [hu.continuousWithinAt.eventually (lt_mem_nhds h)] with b hb
    exact max_eq_right (sub_nonneg.mpr (le_of_lt hb))
  next h =>
    refine (hasDerivWithinAt_const v (Ioi v) (0:ℝ)).congr_of_eventuallyEq ?_
      (max_eq_left (sub_nonpos.mpr (le_of_not_gt h)))
    exact ha.mono fun _ hb => max_eq_left (sub_nonpos.mpr (hb.trans (le_of_not_gt h)))

def refusal (k : ℕ) (h dh : ℝ → ℝ) (z R F v : ℝ) :=
  F * ((1-h v)^(k-1)*dh v) * (1 + if z^k < (1-h v)^k then R else 0)

/-- Integrate the early cost of one refusal. F includes the tilt
evaluated at the terminal root. The cutoff z is a survival probability. -/
theorem early_integral {V : Type} [DecidableEq V] (D : Finset V)
    (hk : 0 < D.card) (u : V → ℝ) (i : V) (h dh : ℝ → ℝ)
    {l p z : ℝ} (R F : ℝ) (hl : l ≤ p) (hu : u i = 1-h l)
    (hz : (1-h p)^D.card ≤ z^D.card)
    (hc : ContinuousOn h (Icc l p)) (hm : MonotoneOn h (Icc l p))
    (hs : ∀ v ∈ Icc l p, h v ≤ 1)
    (hd : ∀ v ∈ Ioo l p, HasDerivWithinAt h (dh v) (Ioi v) v)
    (hi : IntegrableOn (refusal D.card h dh z R F) (Icc l p)) :
    F * early D u (1-h p) z R i =
      ∫ v in l..p, refusal D.card h dh z R F v := by
  let k := D.card
  let g := fun v => (1-h v)^k
  let f := fun v => -(F * ((g v + R*max 0 (g v-z^k))/k))
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have cont : ContinuousOn f (Icc l p) := by
    unfold f g
    fun_prop
  have der (v) (hv : v ∈ Ioo l p) :
      HasDerivWithinAt f (refusal D.card h dh z R F v) (Ioi v) v := by
    have hdv := ((hd v hv).const_sub 1).pow k
    have hx := excess_deriv hdv (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv.2)] with b hb hb'
      have bv : v < b := hb
      have bp : b < p := hb'
      have hbc : b ∈ Icc l p := ⟨hv.1.le.trans bv.le,bp.le⟩
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hs b hbc))
        (sub_le_sub_left (hm (Ioo_subset_Icc_self hv) hbc bv.le) _) k) (z^k)
    refine (((hdv.add (hx.const_mul R)).div_const (k:ℝ)).const_mul F).neg.congr_deriv ?_
    simp only [refusal,Pi.pow_apply]
    change _ = F * ((1-h v)^(k-1)*dh v) * (1 + if z^k < (1-h v)^k then R else 0)
    split <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hl cont der hi]
  unfold f g early
  rw [hu,max_eq_left (sub_nonpos.mpr hz)]
  unfold k
  ring

theorem refusal_bound {V : Type} [DecidableEq V] {π : Finset V → ℝ}
    {time : V → ℝ} {L : List V} {X : Type} [DecidableEq X] (Q : Finset V) (D : Finset X) (hk : 0 < D.card) (u : X → ℝ)
    (h dh : ℝ → ℝ) (z R F : ℝ) (i : V) (slot : X) {a : ℝ}
    (anti : Antitone π) (interior : ∀ P, π P ∈ Ioo (0:ℝ) 1)
    (ord : Ordered time L) (gap : ∀ j ∈ L, time j ≤ 0 ∨ a ≤ time j)
    (n j : ℕ) (Y η dY dη : ℝ → ℝ)
    (mono : AntitoneOn (fun v => Y v * primitive n j (η v)) (Ico a 1)) :
    let l := threshold π time i Q L
    let p := π (run π time Q L)
    let p' := π (run π time (insert i Q) L)
    ContinuousOn (fun v => Y v * primitive n j (η v)) (Icc l p) →
    (∀ v ∈ Ioo l p, HasDerivWithinAt Y (dY v) (Ioi v) v) →
    (∀ v ∈ Ioo l p, HasDerivWithinAt η (dη v) (Ioi v) v) →
    IntegrableOn (ordinary n j Y η dY dη) (Icc l p) →
    u slot = 1-h l → (1-h p)^D.card ≤ z^D.card →
    ContinuousOn h (Icc l p) → MonotoneOn h (Icc l p) →
    (∀ v ∈ Icc l p, h v ≤ 1) →
    (∀ v ∈ Ioo l p, HasDerivWithinAt h (dh v) (Ioi v) v) →
    IntegrableOn (refusal D.card h dh z R F) (Icc l p) →
    Y p' * primitive n j (η p') - Y p * primitive n j (η p) + F*early D u (1-h p) z R slot ≤
      ∫ v in l..p, ordinary n j Y η dY dη v + refusal D.card h dh z R F v := by

  intro l p p' hc hY hη hi hu hz cont hm hs hd he
  have le : l ≤ p := threshold_le_root anti ord i Q
  have int (g : ℝ → ℝ) : IntervalIntegrable g volume l p ↔ IntegrableOn g (Icc l p) :=
    intervalIntegrable_iff_integrableOn_Icc_of_le le eNorm_ne_top
  rw [early_integral D hk u slot h dh R F le hu hz cont hm hs hd he,
    intervalIntegral.integral_add ((int _).mpr hi) ((int _).mpr he)]
  exact add_le_add (adjacent_integral Q i anti interior ord gap n j Y η dY dη mono hc hY hη hi) le_rfl

end AllColours
