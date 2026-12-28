module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Joined.WindowHomogeneous.SquareBounds
public import Joined.WindowPair.LinearRead

@[expose] public section

/-! The cutoff `T` has Gaussian tails: `E exp(T²/288) ≤ 100`, for every cutoff of §16. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {R s τ : ℝ} {f : Finset (Fin N) → ℝ}

theorem side_tail (h : RowSetup d m N v τ R) (hs : |s| ≤ R) {g : Finset (Fin N) → ℝ}
    (hg : ∀ U, g U ≤ Real.exp (|s|/72)*Real.exp (s/72*∑ i ∈ U, v i)) :
    rowMean d m v (rowRate d) s g ≤ 2*Real.exp (|s|/72-s^2/144) := by
  obtain ⟨k₁,k₂,-,-⟩ := h.window.use h.scores.pos.le hs
  have h₀ := mul_nonneg (abs_nonneg s) h.scores.pos.le
  have e : |s/72| = |s|/72 := by rw [abs_div]; norm_num
  have h₁ := rowMean_le_exp h.scores k₁ k₂ (θ := s/72) (A := Real.exp (|s|/72)) (f := g)
    (by rw [e]; linarith) (by
      rw [show s/72*s = s^2/72 by ring,abs_of_nonneg (by positivity)]; linarith [sq_nonneg s])
    (Real.exp_pos _).le hg
  refine h₁.trans (le_of_eq ?_)
  rw [mul_assoc,← Real.exp_add]; congr 2; ring

theorem LeafTest.right (h : LeafTest v f) (hs : 0 ≤ s) (U : Finset (Fin N)) :
    f U ≤ Real.exp (|s|/72)*Real.exp (s/72*∑ i ∈ U, v i) := by
  rw [abs_of_nonneg hs,← Real.exp_add]
  rcases lt_or_ge (∑ i ∈ U, v i) (-1) with hV|hV
  · rw [h.off U (by rw [abs_of_neg (by linarith)]; linarith),thresholdTest,
      if_neg (by linarith)]; exact (Real.exp_pos _).le
  · refine (h.high U).trans (Real.one_le_exp ?_)
    nlinarith

theorem LeafTest.left (h : LeafTest v f) (hs : s ≤ 0) (U : Finset (Fin N)) :
    1-f U ≤ Real.exp (|s|/72)*Real.exp (s/72*∑ i ∈ U, v i) := by
  rw [abs_of_nonpos hs,← Real.exp_add]
  rcases lt_or_ge 1 (∑ i ∈ U, v i) with hV|hV
  · rw [h.off U (by rw [abs_of_pos (by linarith)]; exact hV),thresholdTest,
      if_pos (by linarith),sub_self]; exact (Real.exp_pos _).le
  · refine (by linarith [h.low U] : 1-f U ≤ 1).trans (Real.one_le_exp ?_)
    nlinarith

/-- `2c|s|e^{cs²}` times the tail, for `c = 1/288`. -/
theorem tail_product (s : ℝ) : 2*(1/288)*|s| *Real.exp (1/288*s^2)*(2*Real.exp (|s|/72-s^2/144)) ≤
    2*Real.exp (-(1/576)*s^2) := by
  have h₁ : |s|/72 ≤ Real.exp (|s|/72) := by linarith [Real.add_one_le_exp (|s|/72)]
  have h₂ : Real.exp (|s|/72)*(Real.exp (1/288*s^2)*Real.exp (|s|/72-s^2/144)) ≤
      Real.exp (1/9)*Real.exp (-(1/576)*s^2) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := sq_abs s
    nlinarith [sq_nonneg (|s|/24-1/3)]
  have h₃ : Real.exp (1/9) ≤ 2 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp (1/9) ≤ Real.exp (1/9)^9 := le_self_pow₀ (Real.one_le_exp (by norm_num)) (by norm_num)
    have e : Real.exp (1/9)^9 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    by_contra hc
    have := pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 9
    rw [e] at this; norm_num at this; linarith
  have p := mul_nonneg (Real.exp_pos (1/288*s^2)).le (Real.exp_pos (|s|/72-s^2/144)).le
  calc _ = |s|/72*(Real.exp (1/288*s^2)*Real.exp (|s|/72-s^2/144)) := by ring
    _ ≤ Real.exp (|s|/72)*(Real.exp (1/288*s^2)*Real.exp (|s|/72-s^2/144)) :=
        mul_le_mul_of_nonneg_right h₁ p
    _ ≤ Real.exp (1/9)*Real.exp (-(1/576)*s^2) := h₂
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le

theorem gauss_part {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, 2*Real.exp (-(1/576)*s^2) ≤ 48*Real.sqrt Real.pi := by
  have hi : Integrable fun s : ℝ => 2*Real.exp (-(1/576)*s^2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul 2
  rw [intervalIntegral.integral_of_le hab]
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun s => by positivity)).trans ?_
  rw [integral_const_mul,integral_gaussian,show Real.pi/(1/576) = Real.pi*24^2 by ring,
    Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq (by norm_num)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℕ} {U₀ : Ω → Finset (Fin N)}
  {T : Ω → ℝ}

theorem read_exp (h : RowSetup d m N v τ R) (hf : LeafTest v f) (hT : CutoffRead d m v R f μ L U₀ T) :
    ∫ ω, Real.exp (1/288*T ω^2) ∂μ ≤ 200 := by
  have := hT.prob
  have := h.scores.nonempty
  have hR : 0 ≤ R := by linarith [h.large]
  let ψ (s : ℝ) : ℝ := Real.exp (1/288*s^2)*(1/288*(2*s))
  have hΨ (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (1/288*s^2)) (ψ s) s := by
    have := ((hasDerivAt_pow 2 s).const_mul (1/288:ℝ)).exp
    simpa [ψ] using this
  have cψ : Continuous ψ := by unfold ψ; fun_prop
  let A (s : ℝ) : ℝ := testMean d m v s (fun _ _ => 1) f
  have cA : Continuous A := pathMean_continuous v _
  have h₁ := hT.moment (fun _ _ => 1) hΨ cψ
  simp only [one_mul,integral_const,probReal_univ,one_smul,mul_one] at h₁
  have e₁ : (fun s => ψ s*pathMean d m v s fun n p p' => f (referencePool p')) = fun s => ψ s*A s := by
    funext s; unfold A testMean; simp only [one_mul]
  rw [e₁] at h₁
  have hA (s : ℝ) (hs : |s| ≤ R) : (0 ≤ s → A s ≤ 2*Real.exp (|s|/72-s^2/144)) ∧
      (s ≤ 0 → 1-A s ≤ 2*Real.exp (|s|/72-s^2/144)) := by
    unfold A
    rw [testMean_one]
    refine ⟨fun h₀ => side_tail h hs (LeafTest.right hf h₀),fun h₀ => ?_⟩
    have := side_tail h hs (LeafTest.left hf h₀)
    rwa [rowMean_sub v _ s rowRate_floor.le,rowMean_const v _ s rowRate_floor.le] at this
  have cp : Continuous fun s => ψ s*A s := cψ.mul cA
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cp.intervalIntegrable (μ := volume) (-R) 0) (cp.intervalIntegrable 0 R)
  have cG : Continuous fun s : ℝ => 2*Real.exp (-(1/576)*s^2) := by fun_prop
  have h₂ : ∫ s in (0:ℝ)..R, ψ s*A s ≤ 48*Real.sqrt Real.pi := by
    refine le_trans (intervalIntegral.integral_mono_on hR (cp.intervalIntegrable _ _)
      (cG.intervalIntegrable _ _) fun s hs => ?_) (gauss_part hR)
    have h₀ := (hA s (by rw [abs_of_nonneg hs.1]; exact hs.2)).1 hs.1
    refine le_trans ?_ (tail_product s)
    refine (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (Real.exp_pos _).le (by linarith [hs.1]))).trans
      (le_of_eq ?_)
    rw [abs_of_nonneg hs.1]; ring
  have h₃ : (∫ s in (-R)..0, ψ s*A s)-(∫ s in (-R)..0, ψ s) ≤ 48*Real.sqrt Real.pi := by
    rw [← intervalIntegral.integral_sub (cp.intervalIntegrable _ _) (cψ.intervalIntegrable _ _)]
    refine le_trans (intervalIntegral.integral_mono_on (by linarith)
      ((cp.sub cψ).intervalIntegrable _ _)
      (cG.intervalIntegrable _ _) fun s hs => ?_) (gauss_part (by linarith : -R ≤ 0))
    have h₀ := (hA s (by rw [abs_of_nonpos hs.2]; linarith [hs.1])).2 hs.2
    refine le_trans ?_ (tail_product s)
    have h₄ : 0 ≤ -(1/288*(2*s)) := by linarith [hs.2]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₀
      (mul_nonneg (Real.exp_pos (1/288*s^2)).le h₄)).trans (le_of_eq ?_))
    · change ψ s*A s-ψ s = _; unfold ψ; ring
    · rw [abs_of_nonpos hs.2]; ring
  have h₄ : ∫ s in (-R)..0, ψ s = 1-Real.exp (1/288*(-R)^2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΨ s) (cψ.intervalIntegrable _ _)]
    simp
  have h₅ : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_le_four]⟩
  rw [h₁]
  linarith

/-- Powers of a variable with `E exp(cT²) ≤ C`. -/
theorem eighth_exp (x : ℝ) : (1+|x|)^8 ≤ 2^8+2^8*(24*288^4)*Real.exp (1/288*x^2) := by
  have h₁ : (1+|x|)^8 ≤ 2^8*(1+x^8) := by
    have h₀ := abs_nonneg x
    have e : x^8 = |x|^8 := by rw [Even.pow_abs (by decide)]
    rw [e]
    rcases le_total |x| 1 with h|h
    · have := pow_le_pow_left₀ (by positivity) (by linarith : 1+|x| ≤ 2) 8
      have : 0 ≤ |x|^8 := by positivity
      linarith
    · have := pow_le_pow_left₀ (by positivity) (by linarith : 1+|x| ≤ 2*|x|) 8
      rw [mul_pow] at this; linarith
  have h₂ := Real.pow_div_factorial_le_exp (1/288*x^2) (by positivity) 4
  have h₃ : (1/288*x^2)^4/((4:ℕ).factorial:ℝ) = x^8/(24*288^4) := by
    norm_num [Nat.factorial]; ring
  rw [h₃,div_le_iff₀ (by positivity)] at h₂
  linarith

theorem eighth_two (x : ℝ) : (1+|x|)^8 ≤ 40320*3*(Real.exp x+Real.exp (-x)) := by
  have h₂ := Real.pow_div_factorial_le_exp (1+|x|) (by positivity) 8
  rw [div_le_iff₀ (by positivity)] at h₂
  have h₃ : Real.exp (1+|x|) ≤ 3*(Real.exp x+Real.exp (-x)) := by
    rw [Real.exp_add]
    have := Real.exp_one_lt_d9
    have h₄ : Real.exp |x| ≤ Real.exp x+Real.exp (-x) := by
      rcases abs_cases x with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> linarith [Real.exp_pos x,Real.exp_pos (-x)]
    exact mul_le_mul (by linarith) h₄ (Real.exp_pos _).le (by norm_num)
  have e : ((8:ℕ).factorial:ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [e] at h₂; linarith

end WindowPair
