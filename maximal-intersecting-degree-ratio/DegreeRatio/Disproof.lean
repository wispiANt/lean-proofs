module

public import DegreeRatio.Groups
public import DegreeRatio.Upper

@[expose] public section

/-! The construction, the disproof of Conjecture 2.3, and the case of fixed rank. -/

set_option linter.unusedSectionVars false

open Finset Filter Asymptotics
open scoped Nat Topology
namespace DegreeRatio

/-- The lower bound on the excess given by any seed system. -/
lemma Good.excess {m N D n : ℕ} (h : Good m N D) (hm : 1 ≤ m) (hN : N + 3 * (m + 1) + 1 ≤ n)
    (hn : 2 * (m + 3) ≤ n) : (D : ℝ) * (m + 1) ^ 3 / 3 ≤ E n (m + 3) := by
  obtain ⟨F, hF, x, y, hx, hy⟩ := h.family hm hN hn
  have := div_le_M (Fintype.card_fin n) hF x y
  rw [hx, hy] at this
  push_cast [Nat.cast_sub (by omega : m + 3 ≤ n)] at this
  unfold E
  push_cast
  linarith

lemma choose_aux (m : ℕ) : (m + 4).choose 2 - 2 = (m + 1).choose 2 + 3 * (m + 1) + 1 := by
  have h (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ' k 1]; simp
  rw [h (m + 3), h (m + 2), h (m + 1)]
  omega

lemma two_mul_le_choose {m : ℕ} (hm : 1 ≤ m) : 2 * (m + 3) ≤ (m + 1).choose 2 + 3 * (m + 1) + 1 := by
  have : (m + 1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1]; simp
  have h2 : 2 ≤ m → 1 ≤ m.choose 2 := fun h => Nat.choose_pos h
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    decide
  · have := h2 h; omega

lemma good_el {m : ℕ} (hm : 1 ≤ m) : Good m ((m + 1).choose 2) m ! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact good_factorial k

lemma construction_aux {n r : ℕ} (hr : 4 ≤ r) (hn : (r + 1).choose 2 - 2 ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible r F ∧ ∃ x y : Fin n,
      degree F x = 3 ∧ degree F y = 3 * (n - r + 1) + (r - 3)! * (r - 2) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ r)
  have hm : 1 ≤ m := by omega
  rw [choose_aux] at hn
  exact (good_el hm).family hm hn ((two_mul_le_choose hm).trans hn)

lemma excess_el {n m : ℕ} (hm : 1 ≤ m) (hn : (m + 4).choose 2 - 2 ≤ n) :
    (m ! : ℝ) * (m + 1) ^ 3 / 3 ≤ E n (m + 3) := by
  rw [choose_aux] at hn
  exact (good_el hm).excess hm hn ((two_mul_le_choose hm).trans hn)

lemma tendsto_natSqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b * b)).mono fun _ h => Nat.le_sqrt.2 h

lemma sqrt_isLittleO : (fun n => (Nat.sqrt n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_natSqrt
  filter_upwards [h.eventually_ge_atTop (1 / c)] with n hn
  simp only [Function.comp] at hn
  rw [Real.norm_natCast, Real.norm_natCast]
  have h1 : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  push_cast at h1
  rw [div_le_iff₀ hc] at hn
  nlinarith [(Nat.cast_nonneg (Nat.sqrt n) : (0 : ℝ) ≤ _)]

lemma sqrt_lower {n : ℕ} (hn : 16 ≤ n) : ((Nat.sqrt n : ℝ) - 2) / 19 ≤ M n (Nat.sqrt n) / n := by
  have h4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hle := Nat.sqrt_le n
  have hlt := Nat.lt_succ_sqrt n
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ Nat.sqrt n)
  rw [hm] at hle hlt h4 ⊢
  have hm1 : 1 ≤ m := by omega
  have hch : (m + 4).choose 2 - 2 ≤ n := by
    refine le_trans ?_ hle
    rw [Nat.choose_two_right]
    have : (m + 4) * (m + 4 - 1) / 2 ≤ (m + 3) * (m + 3) := by
      apply Nat.div_le_of_le_mul
      simp only [show m + 4 - 1 = m + 3 by omega]
      nlinarith
    omega
  have hE := excess_el hm1 hch
  have hfac : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.factorial_pos m
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn' : (n : ℝ) ≤ (m + 4) ^ 2 := by
    have : n ≤ (m + 4) ^ 2 := by simp only [Nat.succ_eq_add_one] at hlt; nlinarith
    exact_mod_cast this
  have hrn : ((m + 3 : ℕ) : ℝ) ≤ n := by
    have : m + 3 ≤ n := by nlinarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold E at hE
  rw [div_le_div_iff₀ (by norm_num) hn0]
  push_cast at hE hrn ⊢
  have h5 : ((m : ℝ) + 1) ^ 3 / 3 ≤ M n (m + 3) := by
    have : ((m : ℝ) + 1) ^ 3 / 3 ≤ (m ! : ℝ) * (m + 1) ^ 3 / 3 := by
      gcongr
      nlinarith [pow_pos (by linarith : (0 : ℝ) < m + 1) 3]
    linarith
  have h6 : ((m : ℝ) + 4) ^ 2 ≤ 19 / 3 * (m + 1) ^ 2 := by nlinarith
  calc ((m : ℝ) + 3 - 2) * n ≤ (m + 1) * (19 / 3 * (m + 1) ^ 2) := by
        rw [show (m : ℝ) + 3 - 2 = m + 1 by ring]
        exact mul_le_mul_of_nonneg_left (hn'.trans h6) (by positivity)
    _ = ((m : ℝ) + 1) ^ 3 / 3 * 19 := by ring
    _ ≤ _ := by gcongr

lemma superlinear_sqrt_aux :
    Tendsto (fun n => M n (Nat.sqrt n) / (n : ℝ)) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_natSqrt
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 16).mono fun n hn => sqrt_lower hn) ?_
  exact (tendsto_atTop_add_const_right _ (-2) h).atTop_div_const (by norm_num)

lemma not_conjecture23_aux : ¬ Conjecture23 := by
  intro h
  have h1 : ∀ᶠ n in atTop, 2 ≤ Nat.sqrt n ∧ 2 * Nat.sqrt n ≤ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
    exact ⟨h2, (Nat.mul_le_mul_right _ h2).trans (Nat.sqrt_le n)⟩
  obtain ⟨c, hc⟩ := (h Nat.sqrt h1 sqrt_isLittleO).1.bound
  obtain ⟨n, h2, h3, h4⟩ := (hc.and ((superlinear_sqrt_aux.eventually_gt_atTop c).and
    (eventually_gt_atTop 0))).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  rw [Real.norm_natCast] at h2
  rw [lt_div_iff₀ hn] at h3
  exact absurd ((le_abs_self _).trans h2) (not_le.2 h3)

/-! ### Fixed rank -/

lemma sum_degree {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    ∑ x, degree F x = ∑ S ∈ F, S.card := by
  simp only [degree, card_filter]
  rw [sum_comm]
  simp

/-- The lower bound from the family of all `r`-sets through a point. -/
lemma star_lower {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) : ((n : ℝ) - 1) / (r - 1) ≤ M n r := by
  let v : Fin n := ⟨0, by omega⟩
  let F := layer r fun S : Finset (Fin n) => v ∈ S
  have hF : Admissible r F := star_admissible hr (by simpa using hn) v
  have : Nonempty (Fin n) := ⟨v⟩
  refine le_trans ?_ (ratio_le_M (Fintype.card_fin n) hF)
  have hv : degree F v = F.card := by
    unfold degree; congr 1; exact filter_true_of_mem fun S hS => (mem_layer.1 hS).2
  have h1 : ∑ x, degree F x = F.card * r := by
    rw [sum_degree, sum_congr rfl hF.uniform]; simp
  have h2 : (n - 1) * minDegree F + degree F v ≤ ∑ x, degree F x := by
    rw [← sum_erase_add _ _ (mem_univ v)]
    refine Nat.add_le_add_right ?_ _
    have := card_nsmul_le_sum (univ.erase v) (degree F) (minDegree F) fun x _ => minDegree_le F x
    simpa [card_erase_of_mem] using this
  have h3 : (0 : ℝ) < minDegree F := by exact_mod_cast hF.minDegree_pos
  have h4 : F.card ≤ maxDegree F := hv ▸ le_maxDegree F v
  rw [h1, hv] at h2
  have h5 : ((n : ℝ) - 1) * minDegree F + F.card ≤ F.card * r := by
    have : ((n - 1 : ℕ) : ℝ) * minDegree F + F.card ≤ F.card * r := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have h6 : (F.card : ℝ) ≤ maxDegree F := by exact_mod_cast h4
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold ratio
  rw [div_le_div_iff₀ (by linarith) h3]
  nlinarith

lemma fixed_rank_theta_aux {r : ℕ} (hr : 2 ≤ r) :
    (fun n => M n r) =Θ[atTop] (fun n => (n : ℝ)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  constructor
  · refine IsBigO.of_bound (1 + (r : ℝ) ^ r) ?_
    filter_upwards [eventually_ge_atTop (2 * r)] with n hn
    have h1 := M_le_aux hr hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h0 : 0 ≤ M n r := le_trans (div_nonneg (by linarith) (by linarith)) (star_lower hr hn)
    rw [Real.norm_natCast, Real.norm_of_nonneg h0]
    have : (0 : ℝ) ≤ (r : ℝ) ^ r := by positivity
    nlinarith
  · refine IsBigO.of_bound (2 * (r : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (2 * r)] with n hn
    have h1 := star_lower hr hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have h0 : 0 ≤ M n r := le_trans (div_nonneg (by linarith) (by linarith)) h1
    rw [Real.norm_natCast, Real.norm_of_nonneg h0]
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith

end DegreeRatio
