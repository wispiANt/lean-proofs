module
public import OneSixteenth.General

@[expose] public section


/-! Correlation of a set with a linear form, through the truncated moments of the form. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- Average of the part of a linear form above a threshold, both tails. -/
noncomputable def exc (θ : ℝ) (b : Fin n → ℝ) : ℝ := ex fun x => max (|lin b x| - θ) 0

/-- Antipodally paired points contribute nothing to a linear form. -/
theorem lin_le_exc (G : Finset (Vertex n)) (b : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ x ∈ G, lin b x) / 2^n ≤
      θ * (G.card - (G.filter fun x => anti x ∈ G).card) / 2^n + exc θ b / 2 := by
  let D := G.filter fun x => anti x ∈ G
  have hD : ∑ x ∈ D, lin b x = 0 := by
    have : ∑ x ∈ D, lin b x = ∑ x ∈ D, -lin b x := by
      apply sum_bij' (fun x _ => anti x) (fun x _ => anti x)
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h2, by rwa [anti_anti]⟩
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h2, by rwa [anti_anti]⟩
      · intros; simp
      · intros; simp
      · intro x _; rw [lin_anti, neg_neg]
    rw [sum_neg_distrib] at this; linarith
  have sym : ∑ x : Vertex n, max (lin b x - θ) 0 = (1/2) * ∑ x : Vertex n, max (|lin b x| - θ) 0 := by
    have e (u : ℝ) : max (|u| - θ) 0 = max (u-θ) 0 + max (-u-θ) 0 := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h, max_eq_right (show -u-θ ≤ 0 by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right (show u-θ ≤ 0 by linarith), zero_add]
    have := sum_anti (fun x => max (lin b x - θ) 0)
    simp_rw [lin_anti] at this
    simp_rw [e, sum_add_distrib, this]; ring
  have split : ∑ x ∈ G, lin b x ≤ θ * (G.card - D.card) + ∑ x : Vertex n, max (lin b x - θ) 0 := by
    rw [← sum_filter_add_sum_filter_not G (fun x => anti x ∈ G)]
    change ∑ x ∈ D, lin b x + _ ≤ _
    rw [hD, zero_add]
    have hc : ((G.filter fun x => ¬ anti x ∈ G).card : ℝ) = G.card - D.card := by
      have := card_filter_add_card_filter_not (s := G) (fun x => anti x ∈ G)
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    calc _ ≤ ∑ x ∈ G with ¬ anti x ∈ G, (θ + max (lin b x - θ) 0) :=
          sum_le_sum fun x _ => by linarith [le_max_left (lin b x - θ) 0]
      _ = θ * (G.card - D.card) + ∑ x ∈ G with ¬ anti x ∈ G, max (lin b x - θ) 0 := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc]; ring
      _ ≤ _ := by
          gcongr
          exact subset_univ _
  rw [sym] at split
  unfold exc ex
  rw [div_div, mul_comm _ (2:ℝ), ← div_div, ← add_div]
  refine div_le_div_of_nonneg_right (split.trans (le_of_eq ?_)) two_pow_pos'.le
  ring

theorem exc_neg (θ : ℝ) (b : Fin n → ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    exc θ (fun i => σ i * b i) = exc θ b := by
  unfold exc ex
  congr 1
  let e : Vertex n → Vertex n := fun x i => if σ i = -1 then !(x i) else x i
  have he : Function.Involutive e := by
    intro x; funext i; simp only [e]; split <;> simp
  rw [← Equiv.sum_comp (Function.Involutive.toPerm e he)]
  refine sum_congr rfl fun x _ => ?_
  have : lin (fun i => σ i * b i) (e x) = lin b x := by
    unfold lin
    refine sum_congr rfl fun i _ => ?_
    rw [chi_single, chi_single]
    simp only [e]
    rcases hσ i with h | h
    · have h' : ¬ (σ i = -1) := by rw [h]; norm_num
      simp only [h', ite_false]; rw [h, one_mul]
    · simp only [h, ite_true]; cases x i <;> simp
  change max (|lin (fun i => σ i * b i) (e x)| - θ) 0 = _
  rw [this]

theorem exc_nonneg (θ : ℝ) (b : Fin n → ℝ) : 0 ≤ exc θ b := ex_nonneg fun _ => le_max_right _ _

/-- First-level mass of `c` times an indicator, for a unit scale. -/
theorem ft_lin (φ : Vertex n → ℝ) (b : Fin n → ℝ) : ex (fun x => φ x * lin b x) = ∑ i, b i * ft φ {i} := by
  simp only [lin, mul_sum, ex_sum, ft, ← ex_mul]
  exact sum_congr rfl fun i _ => ex_congr fun x => by ring

/-- The sign form at length `r`, rescaled from the first-level coefficients. -/
theorem first_of_exc (c θ r B s : ℝ) (G : Finset (Vertex n)) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 0 < s)
    (hsum : ∑ i, ft (ind c G) {i} ^ 2 = s^2)
    (hB : exc θ (fun i => r / s * ft (ind c G) {i}) ≤ B) :
    r * s ≤ θ * (c * (G.card - (G.filter fun x => anti x ∈ G).card) / 2^n) + c * B / 2 := by
  have h := lin_le_exc G (fun i => r / s * ft (ind c G) {i}) θ hθ
  have e := ft_lin (ind c G) (fun i => r / s * ft (ind c G) {i})
  rw [ex_ind_mul] at e
  have e2 : ∑ i, r / s * ft (ind c G) {i} * ft (ind c G) {i} = r * s := by
    simp_rw [mul_assoc, ← sq, ← mul_sum, hsum]; field_simp
  rw [e2, mul_div_assoc] at e
  rw [← e]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  have := mul_le_mul_of_nonneg_left hB hc
  linarith [show c * (θ * (G.card - (G.filter fun x => anti x ∈ G).card) / 2^n) =
    θ * (c * (G.card - (G.filter fun x => anti x ∈ G).card) / 2^n) by ring]

end FangHuang
