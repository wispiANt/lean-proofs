module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Location.ClippingScale
public import Joined.Location.Homogeneous

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

noncomputable section

/-- Convex mixtures use the same homogeneous score and slice. -/
def HomogeneousSequence.mixture (s : HomogeneousSequence) (g : (i : ℕ) → Test (s.N i))
    (θ : ℕ → ℝ) : HomogeneousSequence where
  r := s.r
  d := s.d
  coeff := s.coeff
  test := fun i X => (1-θ i)*s.test i X+θ i*g i X

theorem mean_mixture (s : HomogeneousSequence) (g : (i : ℕ) → Test (s.N i))
    (θ : ℕ → ℝ) (i : ℕ) :
    (s.mixture g θ).average i ((s.mixture g θ).test i) =
      s.average i (s.test i)+θ i*(s.average i (g i)-s.average i (s.test i)) := by
  unfold HomogeneousSequence.average expectation HomogeneousSequence.mixture
  simp only [sum_add_distrib, ← mul_sum]
  ring

/-- Homogeneous validity is preserved by a mixture whose L¹ increment
tends to zero and whose upper test has admissible support. -/
theorem homogeneous_mixture_valid (s : HomogeneousSequence) (ε : ℝ)
    (hs : s.Valid ε)
    (g : (i : ℕ) → Test (s.N i)) (θ : ℕ → ℝ)
    (hθ : ∀ᶠ i in atTop, θ i ∈ Set.Icc 0 1)
    (hg : ∀ᶠ i in atTop, ShiftedTest (d := s.d i) (g i) ∧
      (∀ X ∈ slice (s.N i) (s.d i), s.test i X ≤ g i X) ∧
      (∀ rows : Fin (s.r i) → Row (s.N i),
        (∀ a, rows a ∈ slice (s.N i) (s.d i) ∧ 0 < g i (rows a)) →
        ε*s.r i ≤ ((Finset.univ \ Finset.univ.biUnion rows).card : ℝ)))
    (hgain : Tendsto (fun i => θ i * (s.average i (g i)-s.average i (s.test i))) atTop (𝓝 0)) :
    (s.mixture g θ).Valid ε := by
  obtain ⟨hr,hd,hval,hτ,hclose⟩ := hs
  refine ⟨hr,hd,?_,hτ,?_⟩
  · filter_upwards [hval,hg,hθ] with i hi hgi hθi
    refine ⟨⟨?_,?_⟩,?_,hi.2.2⟩
    · intro X hX
      have hF := hi.1.1 X hX
      have hG := hgi.1.1 X hX
      change (1-θ i)*s.test i X+θ i*g i X ∈ Set.Icc 0 1
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθi.2) hF.1) (mul_nonneg hθi.1 hG.1),
        by nlinarith only [mul_le_of_le_one_right (sub_nonneg.mpr hθi.2) hF.2,
          mul_le_of_le_one_right hθi.1 hG.2]⟩
    · intro X hX x hx y hy hxy
      have hF := hi.1.2 X hX x hx y hy hxy
      have hG := hgi.1.2 X hX x hx y hy hxy
      exact add_le_add (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hθi.2))
        (mul_le_mul_of_nonneg_left hG hθi.1)
    · intro rows hrows
      refine hgi.2.2 rows (fun a => ⟨(hrows a).1,(hrows a).2.trans_le ?_⟩)
      change (1-θ i)*s.test i (rows a)+θ i*g i (rows a) ≤ g i (rows a)
      nlinarith only [mul_le_mul_of_nonneg_left (hgi.2.1 _ (hrows a).1) (sub_nonneg.mpr hθi.2)]
  · have h := hclose.add hgain
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h) ?_ ?_
    · exact .of_forall fun i => by unfold HomogeneousSequence.average expectation; positivity
    · filter_upwards [hg,hθ] with i hi hθi
      unfold HomogeneousSequence.average expectation
      rw [← sub_div, ← sum_sub_distrib, ← mul_div_assoc, mul_sum, ← add_div, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro X hX
      change |(1-θ i)*s.test i X+θ i*g i X-s.threshold i X| ≤ _
      have hEq : (1-θ i)*s.test i X+θ i*g i X-s.threshold i X =
          (s.test i X-s.threshold i X)+θ i*(g i X-s.test i X) := by ring
      rw [hEq]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg (mul_nonneg hθi.1 (sub_nonneg.mpr (hi.2.1 X hX)))]


/-- The coefficient selecting a specified mean increment between the
lower and upper end tests. -/
def selectMixture (Y y : ℕ → ℝ) (i : ℕ) : ℝ :=
  if Y i = 0 then 0 else y i/Y i

/-- First use of H in §19.9: the total end gain tends to zero once the
mixture projection bound is available. -/
theorem homogeneous_end_gain_vanishes (H : Stmt_H) (s : HomogeneousSequence)
    (ε : ℝ) (hε : 0 < ε) (hs : s.Valid ε)
    (g : (i : ℕ) → Test (s.N i))
    (hg : ∀ᶠ i in atTop, ShiftedTest (d := s.d i) (g i) ∧
      (∀ X ∈ slice (s.N i) (s.d i), s.test i X ≤ g i X) ∧
      (∀ rows : Fin (s.r i) → Row (s.N i),
        (∀ a, rows a ∈ slice (s.N i) (s.d i) ∧ 0 < g i (rows a)) →
        ε*s.r i ≤ ((Finset.univ \ Finset.univ.biUnion rows).card : ℝ)))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hb₀ : ∀ᶠ i in atTop, 0 < b i)
    (K : ℝ) (hK : 0 < K) (hμ : ∀ᶠ i in atTop, -(K*b i) ≤ s.mu i)
    (hMix : ∀ y : ℕ → ℝ,
      let Y i := s.average i (g i)-s.average i (s.test i)
      (∀ᶠ i in atTop, 0 ≤ y i ∧ y i ≤ Y i) → Tendsto y atTop (𝓝 0) →
      ∀ᶠ i in atTop, (s.mixture g (selectMixture Y y)).budget i ≤ K*(b i+(y i)^(3/2 : ℝ))) :
    Tendsto (fun i => s.average i (g i)-s.average i (s.test i)) atTop (𝓝 0) := by
  let Y (i : ℕ) := s.average i (g i)-s.average i (s.test i)
  have hY : ∀ᶠ i in atTop, 0 ≤ Y i := by
    filter_upwards [hg] with i hi
    change 0 ≤ s.average i (g i) - s.average i (s.test i)
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hi.2.1) (Nat.cast_nonneg _)
  obtain ⟨c,C,hc,hC,hH⟩ := H ε hε
  refine _root_.Location.end_gain_tendsto_of_mixtures Y b ((C+1)*K) (by positivity) hY hb₀ hb (fun y hy hyT => ?_)
  let θ := selectMixture Y y
  have hθ : ∀ᶠ i in atTop, θ i ∈ Set.Icc 0 1 ∧ θ i*Y i = y i := by
    filter_upwards [hy] with i hi
    rcases hi.1.trans hi.2 |>.eq_or_lt with h | h
    · have hz : Y i = 0 := h.symm
      simp only [θ,selectMixture,hz,ite_true,Set.mem_Icc,le_refl,zero_le_one,true_and,mul_zero]
      exact (le_antisymm (hi.2.trans_eq hz) hi.1).symm
    · simp only [θ,selectMixture,h.ne',ite_false,Set.mem_Icc]
      exact ⟨⟨div_nonneg hi.1 h.le,(div_le_one h).mpr hi.2⟩,div_mul_cancel₀ _ h.ne'⟩
  have hgain : Tendsto (fun i => θ i*(s.average i (g i)-s.average i (s.test i))) atTop (𝓝 0) :=
    hyT.congr' (hθ.mono fun _ h => h.2.symm)
  have hvalid := homogeneous_mixture_valid s ε hs g θ (hθ.mono fun _ h => h.1) hg hgain
  have hH' := (hH (s.mixture g θ) hvalid).1
  have hMix' := hMix y hy hyT
  filter_upwards [hH',hMix',hμ,hθ,hy] with i hi hbi hμi hθi hyi
  have hμ' : (s.mixture g θ).mu i = s.mu i+y i := by
    unfold HomogeneousSequence.mu
    rw [mean_mixture]
    change _ + θ i*Y i - _ = _
    rw [hθi.2]
    ring
  have hD : 0 ≤ (s.mixture g θ).discrepancy i := by
    unfold HomogeneousSequence.discrepancy HomogeneousSequence.average expectation
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
      (le_min zero_le_one (abs_nonneg _))) (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hbi hC.le
  rw [hμ'] at hi
  nlinarith only [hi,hh,hμi,mul_nonneg hc.le hD,
    mul_nonneg hK.le (Real.rpow_nonneg hyi.1 (3/2 : ℝ))]

end
end Window.Location
