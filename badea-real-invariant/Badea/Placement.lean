module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Two simultaneous endpoint placements, in the real operator norm. The algebra R
can be the full algebra of bounded real operators. The coefficient subalgebra A
in the last result can contain a non-isometric complex structure.
-/
noncomputable section
namespace Badea

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The sign is supplied by passing either s or -s in the second position. -/
def selector (y s : R) : R := (1 / 2 : ℝ) • (y ^ 2 + s * y)

/-- L and P are the two end copies of t. The other slots of x are arbitrary. -/
theorem selector_exact (x L P : R) (hL : x * L = L ^ 2) (hP : x * P = P ^ 2)
    (hlp : L * P = 0) (hpl : P * L = 0) :
    selector (P - L) (-x) = L ^ 2 ∧ selector (P - L) x = P ^ 2 := by
  have hs : (P - L) ^ 2 = P ^ 2 + L ^ 2 := by
    simp [pow_two, sub_mul, mul_sub, hlp, hpl]
  have half (a : R) : (1 / 2 : ℝ) • (a + a) = a := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  unfold selector
  rw [hs, neg_mul, mul_sub, hP, hL]
  constructor
  · convert half (L ^ 2) using 2
    abel
  · convert half (P ^ 2) using 2
    abel

omit [NormedAlgebra ℝ R] in
private theorem product_error {a b c d : R} {M N α β : ℝ}
    (ha : ‖a‖ ≤ M) (hd : ‖d‖ ≤ N) (hac : ‖a - c‖ ≤ α) (hbd : ‖b - d‖ ≤ β) :
    ‖a * b - c * d‖ ≤ M * β + α * N := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ha hbd (norm_nonneg _) ((norm_nonneg _).trans ha)))
    ((norm_mul_le _ _).trans (mul_le_mul hac hd (norm_nonneg _) ((norm_nonneg _).trans hac))))

theorem selector_error {y s Z x : R} {η : ℝ}
    (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hyZ : ‖y - Z‖ ≤ η) (hsx : ‖s - x‖ ≤ η) :
    ‖selector y s - selector Z x‖ ≤ 3 * η := by
  unfold selector
  rw [← smul_sub, add_sub_add_comm, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/2),
    pow_two, pow_two]
  have hη := (norm_nonneg _).trans hyZ
  linarith [norm_add_le (y * y - Z * Z) (s * y - x * Z),
    product_error hy hZ hyZ hyZ, product_error hs hZ hsx hyZ]

/-- Radial normalization inside any real linear subspace doubles the error at most. -/
theorem normalize_placement (I : Submodule ℝ R) {a b : R} (ha : a ∈ I) (hb : ‖b‖ ≤ 1) :
    ∃ c ∈ I, ‖c‖ ≤ 1 ∧ ‖c - b‖ ≤ 2 * ‖a - b‖ := by
  by_cases h : ‖a‖ ≤ 1
  · exact ⟨a, ha, h, by linarith [norm_nonneg (a - b)]⟩
  have h₁ : 1 < ‖a‖ := lt_of_not_ge h
  have h₀ : 0 < ‖a‖ := by linarith
  refine ⟨‖a‖⁻¹ • a, I.smul_mem _ ha, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹), inv_mul_cancel₀ h₀.ne']
  have hc : ‖a - ‖a‖⁻¹ • a‖ = ‖a‖ - 1 := by
    have hsmall : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁.le
    rw [show a - ‖a‖⁻¹ • a = (1 - ‖a‖⁻¹) • a by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsmall), sub_mul, one_mul,
      inv_mul_cancel₀ h₀.ne']
  have hd := norm_sub_norm_le a b
  have he := norm_sub_le_norm_sub_add_norm_sub (‖a‖⁻¹ • a) a b
  rw [norm_sub_rev _ a, hc] at he
  linarith

private theorem selector_mem (A : Subalgebra ℝ R) (I : Submodule ℝ R) {s u a t : R}
    (hI : ∀ v ∈ A, v * s ^ 2 ∈ I) (hu : u ∈ A) (ha : a ∈ A)
    (hc : Commute s u) (ht : t = s ∨ t = -s) :
    a * selector (u * s) t ∈ I := by
  have h₁ : a * (u * s) ^ 2 ∈ I := by
    rw [pow_two, mul_assoc u s _, ← mul_assoc s u s, hc.eq, mul_assoc u s s,
      ← mul_assoc u u _, ← mul_assoc a _ _, ← pow_two s]
    exact hI _ (A.mul_mem ha (A.mul_mem hu hu))
  have h₂ : a * (s * (u * s)) ∈ I := by
    rw [← mul_assoc s u s, hc.eq, mul_assoc u s s, ← pow_two, ← mul_assoc]
    exact hI _ (A.mul_mem ha hu)
  unfold selector
  rw [mul_smul_comm, mul_add]
  apply I.smul_mem
  apply I.add_mem h₁
  rcases ht with rfl | rfl
  · exact h₂
  · rw [neg_mul, mul_neg]
    exact I.neg_mem h₂

/-- Simultaneous placement with quantitative loss. Use u = (λε)⁻¹ s^(d-1),
so y = u*s, and take a,b to be the two tail polynomials evaluated at s.
Their evaluations at x are c,d. The containment condition on I only requires
that every member of A multiplied by s² lies in I. -/
theorem place_endpoints (A : Subalgebra ℝ R) (I : Submodule ℝ R)
    {s u x L P a b c d : R} {η M α : ℝ}
    (hI : ∀ v ∈ A, v * s ^ 2 ∈ I) (hu : u ∈ A) (hc : Commute s u)
    (ha : a ∈ A) (hb : b ∈ A)
    (hL : x * L = L ^ 2) (hP : x * P = P ^ 2) (hlp : L * P = 0) (hpl : P * L = 0)
    (hZ : ‖P - L‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hη : η ≤ 1)
    (hyZ : ‖u * s - (P - L)‖ ≤ η) (hsx : ‖s - x‖ ≤ η)
    (hM₁ : ‖a‖ ≤ M) (hM₂ : ‖b‖ ≤ M) (hac : ‖a - c‖ ≤ α) (hbd : ‖b - d‖ ≤ α)
    (hL₂ : ‖L ^ 2‖ ≤ 1) (hP₂ : ‖P ^ 2‖ ≤ 1) (ht : ‖c * L ^ 2 + d * P ^ 2‖ ≤ 1) :
    ∃ v ∈ I, ‖v‖ ≤ 1 ∧ ‖v - (c * L ^ 2 + d * P ^ 2)‖ ≤ 4 * (M * (3 * η) + α) := by
  have hy : ‖u * s‖ ≤ 2 := by linarith [norm_sub_norm_le (u * s) (P - L)]
  obtain ⟨hleft, hright⟩ := selector_exact x L P hL hP hlp hpl
  have he₁ := selector_error (x := -x) hy hZ (s := -s) (by simpa using hs) hyZ
    (by rw [neg_sub_neg, norm_sub_rev]; exact hsx)
  have he₂ := selector_error hy hZ hs hyZ hsx
  rw [hleft] at he₁
  rw [hright] at he₂
  have hm := I.add_mem (selector_mem A I hI hu ha hc (Or.inr rfl))
    (selector_mem A I hI hu hb hc (Or.inl rfl))
  obtain ⟨v, hv, hnv, herr⟩ := normalize_placement I hm ht
  refine ⟨v, hv, hnv, herr.trans ?_⟩
  rw [add_sub_add_comm]
  have hsum := (norm_add_le _ _).trans
    (add_le_add (product_error hM₁ hL₂ hac he₁) (product_error hM₂ hP₂ hbd he₂))
  linarith

section

variable [NormOneClass R]
omit [NormedAlgebra ℝ R]

private theorem contraction_power {a : R} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ha)

private theorem power_error {s x : R} {η : ℝ} (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hsx : ‖s - x‖ ≤ η) (n : ℕ) : ‖s ^ n - x ^ n‖ ≤ n * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    exact (product_error (contraction_power hs n) hx ih hsx).trans (by linarith)

/-- Uniform bounds for the tail polynomial evaluated at two contractions.
The majorants B are real operator norms, so can account for the distortion of i. -/
theorem polynomial_tail_bounds {s x : R} {η : ℝ} (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hsx : ‖s - x‖ ≤ η) (F : Finset ℕ) (c : ℕ → R) (B : ℕ → ℝ)
    (hB : ∀ i ∈ F, ‖c i‖ ≤ B i) :
    ‖∑ i ∈ F, c i * s ^ i‖ ≤ ∑ i ∈ F, B i ∧
    ‖(∑ i ∈ F, c i * s ^ i) - ∑ i ∈ F, c i * x ^ i‖ ≤ (∑ i ∈ F, B i * i) * η := by
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (contraction_power hs i)).trans (hB i hi))
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (hB i hi) (power_error hs hx hsx i)
      (norm_nonneg _) ((norm_nonneg _).trans (hB i hi)))

end

/-- The real monomial producing the imaginary endpoint operator. Its coefficient
depends on ε, but the bound only involves the norm of the current J. -/
theorem phase_monomial {s y m J L P : R} {d : ℕ} {ε η : ℝ}
    (hε : ε ≠ 0) (hp : s ^ d = ε • (m * y)) (hm : m ^ 2 = J) (hc : Commute m y)
    (hlp : L * P = 0) (hpl : P * L = 0) (hZ : ‖P - L‖ ≤ 1)
    (hη : η ≤ 1) (hyZ : ‖y - (P - L)‖ ≤ η) :
    (ε ^ 2)⁻¹ • s ^ (2 * d) = J * y ^ 2 ∧
    ‖(ε ^ 2)⁻¹ • s ^ (2 * d) - J * (L ^ 2 + P ^ 2)‖ ≤ ‖J‖ * (3 * η) := by
  have hid : (ε ^ 2)⁻¹ • s ^ (2 * d) = J * y ^ 2 := by
    rw [Nat.mul_comm, pow_mul, hp, smul_pow, inv_smul_smul₀ (pow_ne_zero _ hε),
      hc.mul_pow, hm]
  refine ⟨hid, ?_⟩
  have hz : L ^ 2 + P ^ 2 = (P - L) ^ 2 := by
    rw [add_comm]
    simp [pow_two, sub_mul, mul_sub, hlp, hpl]
  have hy : ‖y‖ ≤ 2 := by linarith [norm_sub_norm_le y (P - L)]
  rw [hid, hz, ← mul_sub, pow_two, pow_two]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((product_error hy hZ hyZ hyZ).trans (by linarith)) (norm_nonneg _))

/-- Choose the accuracy before the new block (and thus before its number of
slots) is known. B majorizes the norm of each coefficient in that block. -/
theorem uniform_place_endpoints (F : Finset ℕ) (B : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [NormOneClass D]
        (A : Subalgebra ℝ D) (I : Submodule ℝ D) (s u x L P : D) (f g : ℕ → D),
      (∀ v ∈ A, v * s ^ 2 ∈ I) → s ∈ A → u ∈ A → Commute s u →
      (∀ i ∈ F, f i ∈ A ∧ ‖f i‖ ≤ B i) → (∀ i ∈ F, g i ∈ A ∧ ‖g i‖ ≤ B i) →
      x * L = L ^ 2 → x * P = P ^ 2 → L * P = 0 → P * L = 0 →
      ‖P - L‖ ≤ 1 → ‖s‖ ≤ 1 → ‖x‖ ≤ 1 → ‖L‖ ≤ 1 → ‖P‖ ≤ 1 →
      ‖u * s - (P - L)‖ ≤ η → ‖s - x‖ ≤ η →
      let target := (∑ i ∈ F, f i * x ^ i) * L ^ 2 + (∑ i ∈ F, g i * x ^ i) * P ^ 2
      ‖target‖ ≤ 1 → ∃ v ∈ I, ‖v‖ ≤ 1 ∧ ‖v - target‖ < δ := by
  let M := ∑ i ∈ F, B i
  let K := ∑ i ∈ F, B i * i
  let C := 4 * (M * 3 + K)
  let η := min 1 (δ / (|C| + 1))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hbound : 4 * (M * (3 * η) + K * η) < δ := by
    have h := (le_div_iff₀ (by positivity : 0 < |C| + 1)).mp
      (show η ≤ δ / (|C| + 1) from min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_left (le_abs_self C) hη.le
    unfold C at h h'
    linarith
  refine ⟨η, hη, hη₁, ?_⟩
  intro D _ _ _ A I s u x L P f g hI hsa hu hc hf hg hL hP hlp hpl hZ hs hx hl hp hyZ hsx target ht
  obtain ⟨hf₁, hf₂⟩ := polynomial_tail_bounds hs hx hsx F f B (fun i hi => (hf i hi).2)
  obtain ⟨hg₁, hg₂⟩ := polynomial_tail_bounds hs hx hsx F g B (fun i hi => (hg i hi).2)
  have hfa : (∑ i ∈ F, f i * s ^ i) ∈ A :=
    A.sum_mem fun i hi => A.mul_mem (hf i hi).1 (A.pow_mem hsa i)
  have hga : (∑ i ∈ F, g i * s ^ i) ∈ A :=
    A.sum_mem fun i hi => A.mul_mem (hg i hi).1 (A.pow_mem hsa i)
  obtain ⟨v, hv, hnv, herr⟩ := place_endpoints A I hI hu hc hfa hga hL hP hlp hpl
    hZ hs hη₁ hyZ hsx hf₁ hg₁ hf₂ hg₂ (contraction_power hl 2) (contraction_power hp 2) ht
  exact ⟨v, hv, hnv, herr.trans_lt hbound⟩

/-- A single bound for all canonical coefficients. The domain of evaluation
has the ordinary complex sup norm. Its codomain only needs a real norm.
Here probe evaluates an operator at a cyclic vector, and orbit consists of
the selected powers of the operator applied to that vector. -/
theorem canonical_coefficient_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (orbit : ι → V)
    (hi : LinearIndependent ℂ orbit) (ev : (ι → ℂ) →ₗ[ℝ] E) (probe : E → V)
    (horbit : ∀ c : ι → ℂ, probe (ev c) = ∑ i, c i • orbit i) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ι → ℂ, ‖ev c‖ ≤ 1 → ∀ i, ‖c i‖ ≤ K := by
  have he : Function.Injective ev := by
    intro c d h
    apply funext
    apply Fintype.linearIndependent_iffₛ.mp hi
    rw [← horbit, ← horbit, h]
  obtain ⟨K, hK, h⟩ := ev.injective_iff_antilipschitz.mp he
  refine ⟨K, by exact_mod_cast hK, fun c hc i => ?_⟩
  exact (norm_le_pi_norm c i).trans ((ZeroHomClass.bound_of_antilipschitz ev h c).trans
    (mul_le_of_le_one_right K.coe_nonneg hc))

/-- Transfer a coefficient bound to the distorted operator norm using the
current block's bound on the complex structure. -/
theorem real_coefficient_bound [NormOneClass R] {J : R} {z : ℂ} {K M : ℝ}
    (hz : ‖z‖ ≤ K) (hJ : ‖J‖ ≤ M) :
    ‖z.re • (1 : R) + z.im • J‖ ≤ K + K * M := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_one, mul_one]
  exact add_le_add ((Complex.abs_re_le_norm z).trans hz)
    (mul_le_mul ((Complex.abs_im_le_norm z).trans hz) hJ (norm_nonneg _) ((norm_nonneg _).trans hz))

end Badea
