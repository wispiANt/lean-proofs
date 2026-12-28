module

public import Joined.PartnerTransition

@[expose] public section

open Finset

namespace WindowRanks

/-- Remaining-fraction centered count, with the potential used in
the first-half partner bridge comparison. -/
noncomputable def bridgePotential (M y : ℕ) (total count θ loss : ℝ) : ℝ :=
  Real.exp (θ * ((count - (total / M) * y) * M / (M - (y : ℝ))) - loss * y)

set_option maxHeartbeats 1000000 in
/-- The genuine one-step supermartingale bound on each fixed prefix
fiber. The revealed prefixes may differ from partner to partner. -/
theorem partner_bridge_prefix_step {α : Type*} [DecidableEq α]
    (q M y k : ℕ) (hhalf : 2 * (y + 1) ≤ M)
    (I O : Finset α) (hO : O.card = M - y)
    (H : Fin q → Finset α) (hd : Disjoint I O)
    (hH : ∀ i, H i ⊆ I) (hk : ∀ i, (H i).card ≤ k)
    (hfit : ∀ i, k - (H i).card ≤ O.card) (x : α) (hx : x ∈ O)
    (θ budget : ℝ) (hθ : |θ| ≤ 1 / 2)
    (hbudget : (q : ℝ) * k / M ≤ budget) :
    let G (i : Fin q) := sliceWithPrefix I O (H i) k
    let S : ℝ := ∑ i, ((H i).card : ℝ)
    let total := (q : ℝ) * k
    let loss := 8 * budget * θ^2
    (∑ X : ∀ i, ↥(G i), bridgePotential M (y + 1) total
        (S + ∑ i, boolCount (decide (x ∈ (X i).val))) θ loss) ≤
      (∏ i, ((G i).card : ℝ)) * bridgePotential M y total S θ loss := by
  classical
  dsimp only
  let G (i : Fin q) := sliceWithPrefix I O (H i) k
  let S : ℝ := ∑ i, ((H i).card : ℝ)
  let total := (q : ℝ) * k
  let loss := 8 * budget * θ^2
  let c := (M : ℝ) / (M - (y : ℝ) - 1)
  let p (i : Fin q) : ℝ := (k - (H i).card : ℕ) / (O.card : ℝ)
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hy : (y : ℝ) + 1 < M := by exact_mod_cast (show y + 1 < M by omega)
  have hhalf' : (2 : ℝ) * ((y : ℝ) + 1) ≤ M := by exact_mod_cast hhalf
  have hN : 0 < (O.card : ℝ) := by
    rw [hO, Nat.cast_sub (by omega)]
    linarith
  have hc : 0 ≤ c := by unfold c; exact div_nonneg hM.le (by linarith)
  have hc₂ : c ≤ 2 := by
    unfold c
    exact (div_le_iff₀ (by linarith : 0 < (M : ℝ) - y - 1)).mpr (by linarith only [hhalf'])
  have htheta : |θ * c| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul hθ hc₂ hc (by norm_num)).trans_eq (by norm_num)
  have hp (i : Fin q) : p i ∈ Set.Icc 0 1 := by
    unfold p
    refine ⟨by positivity, (div_le_one hN).mpr ?_⟩
    exact_mod_cast hfit i
  have hpsum : ∑ i, p i = (total - S) / ((M : ℝ) - y) := by
    have he (i : Fin q) : p i = ((k : ℝ) - (H i).card) / ((M : ℝ) - y) := by
      unfold p
      rw [hO, Nat.cast_sub (show y ≤ M by omega), Nat.cast_sub (hk i)]
    calc
      _ = ∑ i : Fin q, ((k : ℝ) - (H i).card) / ((M : ℝ) - y) :=
        sum_congr rfl fun i _ => he i
      _ = _ := by
        unfold total S
        rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpsum' : ∑ i, p i ≤ 2 * budget := by
    rw [hpsum]
    have hS : 0 ≤ S := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hY : 0 < (M : ℝ) - y := by linarith
    have hbudget' : total ≤ budget * M := (div_le_iff₀ hM).mp hbudget
    have hb : 0 ≤ budget := (show 0 ≤ (q : ℝ) * k / M by positivity).trans hbudget
    have h₂ := mul_le_mul_of_nonneg_right (show (M : ℝ) ≤ 2 * (M - (y : ℝ)) by linarith only [hhalf']) hb
    exact (div_le_iff₀ hY).mpr (by linarith only [hS, hbudget', h₂])
  have hlog : (∑ i, bernoulliLogMGF (p i) (θ * c)) ≤ loss := by
    have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin q))) =>
      (bernoulliLogMGF_bounds (p i) (θ * c) (hp i) htheta).2)
    rw [← sum_mul] at hh
    have hcc : c^2 ≤ 4 := by
      nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₂),
        mul_nonneg (sub_nonneg.mpr hc₂) (show 0 ≤ c + 2 by linarith)]
    unfold loss
    refine hh.trans ?_
    rw [mul_pow, mul_comm (θ ^ 2), ← mul_assoc]
    have hi : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (hp i).1
    have h' := mul_le_mul hpsum' hcc (by positivity : 0 ≤ c^2)
      (show 0 ≤ 2 * budget from hi.trans hpsum')
    exact (mul_le_mul_of_nonneg_right h' (sq_nonneg θ)).trans_eq (by ring)
  let φ (n : ℕ) (s : ℝ) := bridgePotential M n total s θ loss
  change (∑ X : ∀ i, ↥(G i),
    φ (y + 1) (S + ∑ i, boolCount (decide (x ∈ (X i).val)))) ≤
      (∏ i, ((G i).card : ℝ)) * φ y S
  have hpoint (X : ∀ i, ↥(G i)) :
      φ (y + 1) (S + ∑ i, boolCount (decide (x ∈ (X i).val))) =
        (φ y S * Real.exp (-loss)) *
          Real.exp ((θ * c) * ∑ i, (boolCount (decide (x ∈ (X i).val)) - p i)) := by
    unfold φ bridgePotential
    push_cast
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [sum_sub_distrib, hpsum]
    have h := bridge_increment M y S (∑ i, boolCount (decide (x ∈ (X i).val))) total hy hM
    dsimp only [c]
    linear_combination θ * h
  simp_rw [hpoint]
  rw [← mul_sum, prefix_product_exp_sum q I O H k hd hH hk hfit x hx (θ * c)]
  calc
    _ = (∏ i, ((G i).card : ℝ)) * φ y S *
        Real.exp ((∑ i, bernoulliLogMGF (p i) (θ * c)) - loss) := by
      rw [Real.exp_sub]
      rw [Real.exp_neg]
      ring
    _ ≤ _ := by
      have hprod : 0 ≤ ∏ i, ((G i).card : ℝ) :=
        prod_nonneg fun _ _ => Nat.cast_nonneg _
      have hφ : 0 ≤ φ y S := Real.exp_nonneg _
      exact mul_le_of_le_one_right (mul_nonneg hprod hφ)
        ((Real.exp_le_one_iff).mpr (sub_nonpos.mpr hlog))

end WindowRanks
