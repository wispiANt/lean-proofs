module

public import Joined.G4Half.Calculus
public import Joined.G4Half.Score
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Steps of the contact argument at a maximum on the plane `∑ λ_i x_i = 0`. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

/-- The algebra at the contact point. -/
lemma contact_algebra {ι : Type*} [Fintype ι] {l V δ : ι → ℝ} {M η a : ℝ}
    (hl : ∀ i, 0 < l i) (hV : ∀ i, |V i| ≤ M) (hη : 0 < η) (hW : η ≤ ∑ i, l i * V i) :
    -(∑ i, l i * V i * (a + δ i) ^ 2) ≤
      ((∑ i, (l i * M) ^ 2) / η + M * ∑ i, l i) * ∑ i, δ i ^ 2 := by
  set D := ∑ i, l i * V i * δ i
  set X := ∑ i, δ i ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have e : ∑ i, l i * V i * (a + δ i) ^ 2 =
      a ^ 2 * (∑ i, l i * V i) + 2 * a * D + ∑ i, l i * V i * δ i ^ 2 := by
    simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : D ^ 2 ≤ (∑ i, (l i * M) ^ 2) * X := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hX
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.1 (hV i), hl i]
  have h2 : -(M * (∑ i, l i) * X) ≤ ∑ i, l i * V i * δ i ^ 2 := by
    have e2 : -(M * (∑ i, l i) * X) = ∑ i, -(M * (∑ i, l i) * δ i ^ 2) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [e2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : l i ≤ ∑ i, l i := Finset.single_le_sum (fun j _ ↦ (hl j).le) (Finset.mem_univ i)
    have hM : 0 ≤ M := (abs_nonneg _).trans (hV i)
    have a1 : -M ≤ V i := (abs_le.1 (hV i)).1
    have a2 : -(M * l i) ≤ l i * V i := by nlinarith [hl i]
    have a3 : M * l i ≤ M * ∑ i, l i := mul_le_mul_of_nonneg_left hi hM
    nlinarith [sq_nonneg (δ i)]
  have h3 : -(D ^ 2 / η) ≤ a ^ 2 * (∑ i, l i * V i) + 2 * a * D := by
    have : a ^ 2 * η ≤ a ^ 2 * ∑ i, l i * V i := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    have h4 : D ^ 2 / η + 2 * a * D + a ^ 2 * η = (D + a * η) ^ 2 / η := by field_simp; ring
    have h5 : 0 ≤ (D + a * η) ^ 2 / η := by positivity
    linarith
  have h6 : D ^ 2 / η ≤ (∑ i, (l i * M) ^ 2) / η * X := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 hη.le
  rw [e, add_mul]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {l : ι → ℝ} {f : ι → E → ℝ} {s ε : ℝ} {x : ι → E}

/-- What a maximum on the plane `∑ l_i y_i = 0` gives in a direction `y`. -/
def LineFacts (l : ι → ℝ) (f : ι → E → ℝ) (s ε : ℝ) (x : ι → E) : Prop :=
  ∀ y : ι → E, ∑ i, l i • y i = 0 →
    (∑ i, l i * G (f i) s (x i) (y i) = 2 * ε * ∑ i, ⟪x i, y i⟫) ∧
    (∑ i, l i * V2 (f i) s (x i) (y i) ≤ 2 * ε * ∑ i, ‖y i‖ ^ 2)

lemma lineFacts (hfm : ∀ i, Measurable (f i)) (hf0 : ∀ i y, 0 ≤ f i y) (hf1 : ∀ i y, f i y ≤ 1)
    (hp0 : ∀ i x, 0 < heat (f i) s x) (hp1 : ∀ i x, heat (f i) s x < 1) (hs : 0 < s)
    (hmax : ∀ y : ι → E, ∑ i, l i • y i = 0 → ∀ t : ℝ,
      ∑ i, l i * V (f i) s (x i + t • y i) - ε * ∑ i, ‖x i + t • y i‖ ^ 2 ≤
        ∑ i, l i * V (f i) s (x i) - ε * ∑ i, ‖x i‖ ^ 2) : LineFacts l f s ε x := by
  intro y hy
  let g : ℝ → ℝ := fun t ↦ ∑ i, l i * V (f i) s (x i + t • y i) - ε * ∑ i, ‖x i + t • y i‖ ^ 2
  let g' : ℝ → ℝ := fun t ↦ ∑ i, l i * G (f i) s (x i + t • y i) (y i) -
    ε * ∑ i, (2 * ⟪x i, y i⟫ + 2 * t * ‖y i‖ ^ 2)
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ ∑ i, l i * V (f i) s (x i + t • y i))
        (∑ i, l i * G (f i) s (x i + t • y i) (y i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_V (hfm i) (hf0 i) (hf1 i) hs (hp0 i) (hp1 i)
        (x i) (y i) t).const_mul (l i)
    have h2 : HasDerivAt (fun t : ℝ ↦ ∑ i, ‖x i + t • y i‖ ^ 2)
        (∑ i, (2 * ⟪x i, y i⟫ + 2 * t * ‖y i‖ ^ 2)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have e : (fun t : ℝ ↦ ‖x i + t • y i‖ ^ 2) =
          fun t ↦ ‖x i‖ ^ 2 + 2 * ⟪x i, y i⟫ * t + ‖y i‖ ^ 2 * t ^ 2 := by
        funext t
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
        ring
      rw [e]
      have h3 := (((hasDerivAt_id t).const_mul (2 * ⟪x i, y i⟫)).const_add (‖x i‖ ^ 2)).add
        ((hasDerivAt_pow 2 t).const_mul (‖y i‖ ^ 2))
      refine h3.congr_deriv ?_
      simp; ring
    exact h1.sub (h2.const_mul ε)
  have hgm : ∀ t, g t ≤ g 0 := by
    intro t
    simpa [g] using hmax y hy t
  have hg2 : HasDerivAt g' (∑ i, l i * V2 (f i) s (x i) (y i) -
      ε * ∑ i, 2 * ‖y i‖ ^ 2) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_G (hfm i) (hf0 i) (hf1 i) hs (hp0 i) (hp1 i) (x i) (y i)).const_mul (l i))
      (HasDerivAt.const_mul ε (HasDerivAt.fun_sum fun i _ ↦ ?_))
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (‖y i‖ ^ 2))).const_add
      (2 * ⟪x i, y i⟫)
    simpa using this
  constructor
  · have h1 : IsLocalMax g 0 := Eventually.of_forall hgm
    have h2 := h1.hasDerivAt_eq_zero (hg 0)
    simp only [g', zero_smul, add_zero, mul_zero, zero_mul, ← Finset.mul_sum] at h2
    linarith
  · have := second_deriv_nonpos hg hg2 hgm
    rw [← Finset.mul_sum] at this
    linarith

/-- Second derivatives, summed over a basis. -/
lemma second_sum {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {c : κ → ι → ℝ}
    (hc : ∀ k, ∑ i, l i * c k i = 0) (hc1 : ∀ i, ∑ k, c k i ^ 2 = 1)
    (hline : LineFacts l f s ε x) :
    ∑ i, l i * ∑ j, V2 (f i) s (x i) (b j) ≤ 2 * ε * ((Fintype.card ι : ℝ) * d) := by
  have h1 : ∀ k j, ∑ i, l i * (c k i ^ 2 * V2 (f i) s (x i) (b j)) ≤
      2 * ε * ∑ i, c k i ^ 2 := by
    intro k j
    have hy : ∑ i, l i • (c k i • b j) = 0 := by
      simp only [smul_smul, ← Finset.sum_smul, hc k, zero_smul]
    have := (hline _ hy).2
    simpa [V2_smul, norm_smul, mul_pow, b.norm_eq_one] using this
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 k j
  have e1 : ∑ k, ∑ j, ∑ i, l i * (c k i ^ 2 * V2 (f i) s (x i) (b j)) =
      ∑ i, l i * ∑ j, V2 (f i) s (x i) (b j) := by
    calc _ = ∑ k, ∑ i, c k i ^ 2 * (l i * ∑ j, V2 (f i) s (x i) (b j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, hc1, one_mul]
  have e2 : ∑ k, ∑ _j : Fin d, 2 * ε * ∑ i, c k i ^ 2 = 2 * ε * ((Fintype.card ι : ℝ) * d) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [e1, e2] at h2
  exact h2

/-- First derivatives almost agree. -/
lemma first_diff [DecidableEq ι] (hl : ∀ i, 0 < l i) {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (i₀ : ι)
    (hline : LineFacts l f s ε x) (j : Fin d) (i : ι) :
    G (f i) s (x i) (b j) - G (f i₀) s (x i₀) (b j) =
      2 * ε * (⟪x i, b j⟫ / l i - ⟪x i₀, b j⟫ / l i₀) := by
  by_cases hi : i = i₀
  · subst hi; simp
  let y : ι → E := Pi.single i (l i₀ • b j) + Pi.single i₀ (-(l i) • b j)
  have hs' : ∀ F : ι → E → ℝ, (∀ k, F k 0 = 0) → ∑ k, F k (y k) =
      F i (l i₀ • b j) + F i₀ (-(l i) • b j) := by
    intro F hF
    rw [← Finset.sum_subset (Finset.subset_univ {i, i₀}), Finset.sum_pair hi]
    · simp [y, hi, Ne.symm hi]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [y, hk.1, hk.2, hF]
  have hy : ∑ k, l k • y k = 0 := by
    simp only [y, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, smul_smul, ← add_smul]
    rw [show l i * l i₀ + l i₀ * -(l i) = 0 by ring, zero_smul]
  have h1 := (hline y hy).1
  rw [hs' (fun k v ↦ l k * G (f k) s (x k) v) (by simp),
    hs' (fun k v ↦ ⟪x k, v⟫) (by simp)] at h1
  simp only [G_smul, real_inner_smul_right] at h1
  have a1 := (hl i).ne'
  have a2 := (hl i₀).ne'
  have : l i * l i₀ *
      (G (f i) s (x i) (b j) - G (f i₀) s (x i₀) (b j)) = l i * l i₀ *
      (2 * ε * (⟪x i, b j⟫ / l i - ⟪x i₀, b j⟫ / l i₀)) := by
    field_simp
    linarith
  exact mul_left_cancel₀ (mul_ne_zero a1 a2) this

lemma first_diff_sum {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (i₀ : ι)
    {δ : Fin d → ι → ℝ} (hδ : ∀ j i, δ j i = 2 * ε * (⟪x i, b j⟫ / l i - ⟪x i₀, b j⟫ / l i₀))
    {A : ℝ} (hε0 : 0 < ε) (hX : ε * ∑ i, ‖x i‖ ^ 2 ≤ A) :
    ∑ j, ∑ i, δ j i ^ 2 ≤
      8 * ε * (∑ i, (1 / l i) ^ 2) * (1 + (Fintype.card ι : ℝ)) * A := by
  set L : ℝ := ∑ i, (1 / l i) ^ 2
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn0 : 0 ≤ n := by positivity
  set X := ∑ i, ‖x i‖ ^ 2
  have hinv : ∀ i, (1 / l i) ^ 2 ≤ L := fun i ↦
    Finset.single_le_sum (f := fun i ↦ (1 / l i) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h1 : ∀ j i, δ j i ^ 2 ≤ 8 * ε ^ 2 * L * (⟪x i, b j⟫ ^ 2 + ⟪x i₀, b j⟫ ^ 2) := by
    intro j i
    rw [hδ, mul_pow]
    have h2 : (⟪x i, b j⟫ / l i) ^ 2 ≤ L * ⟪x i, b j⟫ ^ 2 := by
      rw [div_eq_mul_one_div, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hinv i) (sq_nonneg _)
    have h3 : (⟪x i₀, b j⟫ / l i₀) ^ 2 ≤ L * ⟪x i₀, b j⟫ ^ 2 := by
      rw [div_eq_mul_one_div, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hinv i₀) (sq_nonneg _)
    have h4 : (⟪x i, b j⟫ / l i - ⟪x i₀, b j⟫ / l i₀) ^ 2 ≤
        2 * (L * (⟪x i, b j⟫ ^ 2 + ⟪x i₀, b j⟫ ^ 2)) := by
      nlinarith [sq_nonneg (⟪x i, b j⟫ / l i + ⟪x i₀, b j⟫ / l i₀)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (2 * ε) ^ 2 by positivity)]
  have h5 : ∑ j, ∑ i, δ j i ^ 2 ≤ 8 * ε ^ 2 * L * (X + n * ‖x i₀‖ ^ 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ h1 j i).trans (le_of_eq ?_)
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, b.sum_sq_inner_left, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, X, n]
  have h6 : ‖x i₀‖ ^ 2 ≤ X :=
    Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have h7 : X + n * ‖x i₀‖ ^ 2 ≤ (1 + n) * X := by nlinarith
  calc _ ≤ 8 * ε ^ 2 * L * ((1 + n) * X) := h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    _ = 8 * ε * L * (1 + n) * (ε * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

end HalfBound
