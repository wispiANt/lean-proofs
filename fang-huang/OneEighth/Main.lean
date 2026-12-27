module
public import OneEighth.Finish
public import OneEighth.Cases
public import OneEighth.Truncation
public import OneEighth.Edges
public import OneEighth.SmallFaces

@[expose] public section
/-! Fang–Huang Question 3.2 at density one eighth. -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem coe_cube (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (hC : 0 < C.card) (s : Finset (Fin n)) :
    coe C s ^ 2 = if s ⊆ Q then 1 else 0 := by
  have h0 : (C.card : ℝ) ≠ 0 := by positivity
  rw [coe_sq]
  split
  · next hs =>
    obtain ⟨x0, hx0⟩ := card_pos.mp hC
    have : ∑ x ∈ C, chi s x = C.card * chi s x0 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      unfold chi
      refine prod_congr rfl fun i hi => ?_
      rw [(hc x).mp hx ⟨i, hs hi⟩, (hc x0).mp hx0 ⟨i, hs hi⟩]
    rw [mass, this, mul_pow, chi_sq, mul_one, div_self (pow_ne_zero 2 h0)]
  · next hs => rw [mass_zero C Q b hc s hs, zero_div]

/-- The level score of a codimension-three subcube. -/
theorem cube_score (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (hC : 0 < C.card) (hQ : Q.card = 3)
    (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1), f j * lev C j = f 0 + 3 * f 1 + 3 * f 2 + f 3 := by
  rw [← sum_levels]
  simp_rw [coe_cube C Q b hc hC, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (univ.filter fun s : Finset (Fin n) => s ⊆ Q) = Q.powerset := by ext s; simp
  rw [this, sum_powerset_apply_card (fun j => f j), hQ]
  simp [sum_range_succ, Nat.choose]

theorem trunc_comparison (hn : 6 ≤ n) (t : ℕ) (ht : 3 ≤ t) (htn : t ≤ n)
    (F C : Finset (Vertex n)) (hf : F.card = 2 ^ (n-3)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hQ : Q.card = 3) (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    cost (truncCost t) C ≤ cost (truncCost t) F := by
  have hm : ∀ i j, i ≤ j → j ≤ n → truncCost t i ≤ truncCost t j := by
    intro i j hij _
    unfold truncCost
    exact_mod_cast (show min i t ≤ min j t by omega)
  obtain ⟨G, hG, hle, hd⟩ := exists_downClosed (truncCost t) hm F
  refine le_trans ?_ hle
  have hCc : C.card = 2 ^ (n-3) := by rw [cube_card C Q b hc, hQ]
  have hGc : G.card = 2 ^ (n-3) := hG.trans hf
  have hC0 : 0 < C.card := by rw [hCc]; positivity
  have hG0 : 0 < G.card := by rw [hGc]; positivity
  have hp : (2 : ℝ)^n = 8 * G.card := by
    rw [hGc]; push_cast
    conv_lhs => rw [show n = 3 + (n-3) by omega, pow_add]
    norm_num
  have alt := four_cases G (by omega) hp hd
  have cmp := level_comparison n t hn ht htn (lev G) (lev_nonneg G) (lev_zero G hG0)
    (levels_total G hp) (tau G) rfl (distance_row G hG0) (top_le G hd)
    ⟨tau_nonneg G hp, tau_le_one G hp hd⟩ alt
  have e1 := cost_levels t G hG0
  have e2 := cost_levels t C hC0
  rw [cube_score C Q b hc hC0 hQ (fun j => (lam n t j : ℝ))] at e2
  have cc : (C.card : ℝ) = G.card := by rw [hCc, hGc]
  rw [cc] at e2
  have p2 : (0 : ℝ) < 2^n := by positivity
  have := mul_le_mul_of_nonneg_left cmp (sq_nonneg (G.card : ℝ))
  rw [← e1, ← e2] at this
  change -(2:ℝ)^n * cost (truncCost t) G ≤ -(2:ℝ)^n * cost (truncCost t) C at this
  refine le_of_mul_le_mul_left ?_ p2
  linarith

/-- Fang–Huang Question 3.2 at density one eighth, in every dimension. -/
theorem atCodimension_three : AtCodimension 3 := by
  intro n hn a _ hm hc F C hf Q b hq he
  by_cases hs : n ≤ 5
  · exact smallFaces 3 (by omega) hn (by omega) a hm F C hf Q b hq he
  have eq : F.card = C.card := by rw [cube_card C Q b he, hq, hf]
  apply cost_le_of_trunc a hm hc F C eq
  intro t ht hu
  by_cases h3 : 3 ≤ t
  · exact trunc_comparison (by omega) t h3 hu F C hf Q b hq he
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · have cap (F : Finset (Vertex n)) : cost (truncCost 1) F = F.card * ((F.card : ℝ) - 1) := by
      have h (x y : Vertex n) : truncCost 1 (hammingDist x y) =
          1 - (if x = y then (1 : ℝ) else 0) := by
        by_cases hi : x = y
        · simp [hi, truncCost]
        have hn : 1 ≤ hammingDist x y := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hi)
        simp [hi, truncCost, min_eq_right hn]
      unfold cost
      conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      simp [h, sum_sub_distrib, hx]
    rw [cap, cap, eq]
  · exact cap_two F C Q b he (by rw [hq, hf])

end FangHuang
