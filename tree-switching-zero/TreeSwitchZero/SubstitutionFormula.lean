module

public import TreeSwitchZero.SubstitutionInduction

@[expose] public section


/-!
# The critical substitution

Wu–Yang (8)–(10). The functionals φᵢ extract components in the basis
(q, I). Applying a functional to the equation ∑ yⱼ aⱼ = t q yields
exactly the substitution equation for λᵢ = aᵢ yᵢ. The scalar field F
can be the fraction field of the polynomial ring P in the x variables.
-/

namespace TreeSwitchZero.Substitution

open MvPolynomial Finset

variable {ι K P F : Type} [DecidableEq ι] [Field K] [CommRing P] [Algebra K P]
  [Field F] {s I : Finset ι} {a : ι → P} {q : P}

/-- Formula (9) on individual parameter variables. -/
noncomputable def solve (s I : Finset ι) (a : ι → P) (f : P →+* F)
    (φ : ι → P →ₗ[K] K) (i : ι) : MvPolynomial ι F :=
  if i ∈ I then
    - C (f (a i)) * ∑ j ∈ s \ I,
      C (f (algebraMap K P (φ i (a j)))) * X j * C (f (a j))⁻¹
  else X i

/-- Extract one coordinate of a scalar relation. -/
lemma coordinate (hs : I ⊆ s) (φ : ι → P →ₗ[K] K)
    (hq : ∀ i ∈ I, φ i q = 0)
    (dual : ∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0)
    {y : ι → K} (hy : y ∈ relations K s a q) {i : ι} (hi : i ∈ I) :
    (∑ j ∈ s \ I, φ i (a j) * y j) = -y i := by
  obtain ⟨t, ht⟩ := hy
  have hh := congrArg (φ i) ht
  rw [map_sum, map_smul, hq i hi, smul_zero, ← sum_sdiff hs] at hh
  have eq : ∑ j ∈ I, φ i (y j • a j) = y i := by
    rw [sum_eq_single_of_mem i hi]
    · simp [dual i hi i hi]
    intro j hj hji
    simp [dual i hi j hj, hji]
  rw [eq] at hh
  apply eq_neg_of_add_eq_zero_left
  convert hh using 2
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

lemma solve_point (hs : I ⊆ s) (φ : ι → P →ₗ[K] K)
    (hq : ∀ i ∈ I, φ i q = 0)
    (dual : ∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0)
    (f : P →+* F) (ha : ∀ j ∈ s \ I, f (a j) ≠ 0)
    {y : ι → K} (hy : y ∈ relations K s a q) (i : ι) :
    eval (f ∘ point a y) (solve s I a f φ i) = f (point a y i) := by
  by_cases hi : i ∈ I
  · rw [solve, ite_eq_left hi, map_mul, map_neg, eval_C, map_sum]
    have he : (∑ j ∈ s \ I, eval (f ∘ point a y)
        (C (f (algebraMap K P (φ i (a j)))) * X j * C (f (a j))⁻¹)) =
        f (algebraMap K P (∑ j ∈ s \ I, φ i (a j) * y j)) := by
      rw [map_sum, map_sum]
      apply sum_congr rfl
      intro j hj
      rw [map_mul, map_mul, eval_C, eval_X, eval_C, Function.comp_apply, point,
        map_mul, map_mul, map_mul, mul_comm (f (a j)), ← mul_assoc, mul_assoc,
        mul_inv_cancel₀ (ha j hj), mul_one]
    rw [he, coordinate hs φ hq dual hy hi, map_neg, map_neg, neg_mul_neg, point, map_mul]
  simp [solve, hi]

/-- Every critical relation factors through the chosen substitution. -/
theorem vanishes_of_substituted_zero (hs : I ⊆ s) (φ : ι → P →ₗ[K] K)
    (hq : ∀ i ∈ I, φ i q = 0)
    (dual : ∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0)
    (f : P →+* F) (hf : Function.Injective f) (ha : ∀ j ∈ s \ I, f (a j) ≠ 0)
    {G : MvPolynomial ι P} (hG : eval₂Hom (C.comp f) (solve s I a f φ) G = 0) :
    Vanishes a (relations K s a q) G := by
  intro y hy
  have eq : ∀ H : MvPolynomial ι P,
      eval (f ∘ point a y) (eval₂Hom (C.comp f) (solve s I a f φ) H) =
        f (eval (point a y) H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C x => simp
    | add H J hH hJ => rw [map_add, map_add, hH, hJ, map_add, map_add]
    | mul_X H i hH =>
      rw [map_mul, map_mul, hH, eval₂Hom_X', solve_point hs φ hq dual f ha hy,
        map_mul, eval_X, map_mul]
  apply hf
  rw [← eq, hG, map_zero, map_zero]

/-- Equation (10) for the numerator H under the coefficient and
projection hypotheses in Regular. -/
theorem injective_substitution [Infinite K] [IsDomain P] {U : P → Prop}
    (reg : Regular K s a q U) (hs : I ⊆ s) (φ : ι → P →ₗ[K] K)
    (hq : ∀ i ∈ I, φ i q = 0)
    (dual : ∀ i ∈ I, ∀ j ∈ I, φ i (a j) = if j = i then 1 else 0)
    (f : P →+* F) (hf : Function.Injective f) (ha : ∀ j ∈ s \ I, f (a j) ≠ 0)
    {G : MvPolynomial ι P} (hg : ∀ d, Allowed s U d (G.coeff d))
    (hG : eval₂Hom (C.comp f) (solve s I a f φ) G = 0) :
    G = 0 :=
  injective reg hg (vanishes_of_substituted_zero hs φ hq dual f hf ha hG)


end TreeSwitchZero.Substitution
