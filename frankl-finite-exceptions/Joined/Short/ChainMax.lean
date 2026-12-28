module

public import Joined.RoundingLinearMaximal
public import Joined.Short.ChainMgf

@[expose] public section

/-! The largest change of the score within `W` ranks of the centre has
second moment `O(W)`. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

theorem prefix_second_moment {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {c : Fin n → ℝ}
    (hc : ∑ x, c x = 0) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    (𝔼 e : Equiv.Perm (Fin n), (score c (orderedPrefix e k))^2) ≤ k * C^2 := by
  rw [uniform_order_prefix hkn (fun X => (score c X)^2)]
  have h := centered_slice_second_moment (univ : Finset (Fin n)) c hk (by simpa using hkn) hc
  simp only [card_univ, Fintype.card_fin] at h
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard : (0 : ℝ) < ((univ : Finset (Fin n)).powersetCard k).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hkn
  have hsum : ∑ x, (c x)^2 ≤ n * C^2 := by
    calc
      _ ≤ ∑ _x : Fin n, C^2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
      _ = _ := by simp
  rw [expect_eq_sum_div_card]
  unfold slice score
  rw [div_le_iff₀ hcard]
  refine h.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤
    (((univ : Finset (Fin n)).powersetCard k).card : ℝ) * ((k : ℝ) / n) by positivity)
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- The largest change of a prefix sum within `W` positions. -/
noncomputable def prefixDev {n : ℕ} (c : Fin n → ℝ) (k W : ℕ) (e : Equiv.Perm (Fin n)) : ℝ :=
  (range (2 * W + 1)).sup' nonempty_range_add_one fun j =>
    |score c (orderedPrefix e (k - W + j)) - score c (orderedPrefix e k)|

theorem prefixDev_nonneg {n : ℕ} (c : Fin n → ℝ) (k W : ℕ) (e : Equiv.Perm (Fin n)) :
    0 ≤ prefixDev c k W e :=
  (abs_nonneg _).trans (le_sup' (fun j =>
    |score c (orderedPrefix e (k - W + j)) - score c (orderedPrefix e k)|)
    (mem_range.mpr (Nat.succ_pos _)))

theorem prefixDev_second_moment {n k W : ℕ} (hk : 2 ≤ k - W) (hL : (k + W) + (k + W) ≤ n)
    {c : Fin n → ℝ} (hc : ∑ x, c x = 0) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    (𝔼 e : Equiv.Perm (Fin n), (prefixDev c k W e)^2) ≤ 5000 * C^2 * W := by
  classical
  have hmax := rounding_linear_prefix_maximal hk rfl hL c hc
  dsimp only at hmax
  let B (t : ℕ) (o : Equiv.Perm (Fin n)) :=
    (((n - k : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) * score c (orderedPrefix o t)
  let Mx (o : Equiv.Perm (Fin n)) :=
    (range (2 * W + 1)).sup' nonempty_range_add_one fun j => |B (k - W + j) o - B k o|
  change (𝔼 o, (Mx o)^2) ≤ _ at hmax
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hBk (o) : B k o = score c (orderedPrefix o k) := by
    dsimp only [B]; rw [div_self hnk.ne', one_mul]
  have hMx (o) : 0 ≤ Mx o := (abs_nonneg _).trans
    (le_sup' (fun j => |B (k - W + j) o - B k o|) (mem_range.mpr (Nat.succ_pos _)))
  have hpt (o : Equiv.Perm (Fin n)) : prefixDev c k W o ≤
      2 * Mx o + (W : ℝ) / ((n - k : ℕ) : ℝ) * |score c (orderedPrefix o k)| := by
    refine sup'_le _ _ fun j hj => ?_
    have hj' : j ≤ 2 * W := Nat.lt_succ_iff.mp (mem_range.mp hj)
    let t := k - W + j
    have ht : t ≤ k + W := by omega
    have hnt : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
    let ρ : ℝ := ((n - t : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)
    have hst : score c (orderedPrefix o t) = ρ * B t o := by
      dsimp only [ρ, B]; field_simp
    have hρ₀ : 0 ≤ ρ := by positivity
    have hρ₂ : ρ ≤ 2 := by
      rw [div_le_iff₀ hnk]
      exact_mod_cast (show n - t ≤ 2 * (n - k) by omega)
    have hρ₁ : |ρ - 1| ≤ (W : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [div_sub_one hnk.ne', abs_div, abs_of_pos hnk]
      refine div_le_div_of_nonneg_right ?_ hnk.le
      rw [Nat.cast_sub (show t ≤ n by omega), Nat.cast_sub (show k ≤ n by omega), abs_le]
      have h1 : (t : ℝ) ≤ k + W := by exact_mod_cast ht
      have h2 : (k : ℝ) ≤ t + W := by exact_mod_cast (show k ≤ t + W by omega)
      constructor <;> linarith
    have hle : |B t o - B k o| ≤ Mx o := le_sup' (fun j => |B (k - W + j) o - B k o|) hj
    change |score c (orderedPrefix o t) - score c (orderedPrefix o k)| ≤ _
    have he : score c (orderedPrefix o t) - score c (orderedPrefix o k) =
        ρ * (B t o - B k o) + (ρ - 1) * score c (orderedPrefix o k) := by
      rw [hst, hBk]; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hρ₀]
      exact mul_le_mul hρ₂ hle (abs_nonneg _) (by norm_num)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hρ₁ (abs_nonneg _)
  have hsq := prefix_second_moment (show 2 ≤ k by omega) (show k ≤ n by omega) hc hC
  have hsum : ∑ x, (c x)^2 ≤ n * C^2 := by
    calc
      _ ≤ ∑ _x : Fin n, C^2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
      _ = _ := by simp
  let ω : ℝ := (W : ℝ) / ((n - k : ℕ) : ℝ)
  calc
    _ ≤ 𝔼 o : Equiv.Perm (Fin n),
        (8 * (Mx o)^2 + 2 * ω^2 * (score c (orderedPrefix o k))^2) := by
      refine expect_le_expect fun o _ => ?_
      refine (pow_le_pow_left₀ (prefixDev_nonneg c k W o) (hpt o) 2).trans ?_
      have := sq_nonneg (2 * Mx o - ω * |score c (orderedPrefix o k)|)
      have h := sq_abs (score c (orderedPrefix o k))
      change (2 * Mx o + ω * |score c (orderedPrefix o k)|)^2 ≤ _
      rw [← h]
      nlinarith
    _ = 8 * (𝔼 o, (Mx o)^2) + 2 * ω^2 * 𝔼 o, (score c (orderedPrefix o k))^2 := by
      rw [expect_add_distrib, mul_expect, mul_expect]
    _ ≤ 8 * (512 * (W : ℝ) / n * (n * C^2)) + 2 * ω^2 * (k * C^2) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hmax.trans
        (mul_le_mul_of_nonneg_left hsum (by positivity))) (by norm_num))
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ ≤ _ := by
      have hω : ω^2 * k ≤ W := by
        have h1 : ω ≤ 1 := by
          rw [div_le_one hnk]
          exact_mod_cast (show W ≤ n - k by omega)
        have h2 : ω * k ≤ W := by
          dsimp only [ω]
          rw [div_mul_eq_mul_div, div_le_iff₀ hnk]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k ≤ n - k by omega))
            (Nat.cast_nonneg _)
        have h0 : 0 ≤ ω := by positivity
        have h3 : ω * (ω * k) ≤ 1 * W := mul_le_mul h1 h2 (by positivity) zero_le_one
        calc
          _ = ω * (ω * k) := by ring
          _ ≤ _ := by linarith
      have e : 8 * (512 * (W : ℝ) / n * (n * C^2)) = 4096 * C^2 * W := by field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hω (sq_nonneg C)
      nlinarith [mul_nonneg (sq_nonneg C) (Nat.cast_nonneg (α := ℝ) W)]

variable {a : Parameters} {b : Split a}

/-- The largest change of the score within `W` ranks of the centre. -/
noncomputable def chainDev (hm : b.m ≤ a.n) (q : PrecisionScore a.n) (W : ℕ)
    (o : ChainOrders b) : ℝ :=
  prefixDev (insideCoeff hm q.coeff) b.K W o.1 + prefixDev (outsideCoeff hm q.coeff) b.g W o.2

theorem chainDev_nonneg (hm : b.m ≤ a.n) (q : PrecisionScore a.n) (W : ℕ) (o : ChainOrders b) :
    0 ≤ chainDev hm q W o := add_nonneg (prefixDev_nonneg _ _ _ _) (prefixDev_nonneg _ _ _ _)

theorem score_change_le_chainDev (hm : b.m ≤ a.n) (q : PrecisionScore a.n) {W : ℕ}
    (hK : W ≤ b.K) (hg : W ≤ b.g) (o : ChainOrders b) {j : ℤ} (h₁ : -(W : ℤ) ≤ j) (h₂ : j ≤ W) :
    |score q.coeff ((chainOfOrders o).row j) - centralScore q o| ≤ chainDev hm q W o := by
  unfold centralScore
  rw [chain_score hm, chain_score hm]
  let i := (j + W).toNat
  let i' := (W - j).toNat
  have e₁ : ((b.K : ℤ) + j).toNat = b.K - W + i := by omega
  have e₂ : ((b.g : ℤ) - j).toNat = b.g - W + i' := by omega
  have e₃ : ((b.K : ℤ) + 0).toNat = b.K := by omega
  have e₄ : ((b.g : ℤ) - 0).toNat = b.g := by omega
  rw [e₁, e₂, e₃, e₄]
  have p₁ := le_sup' (fun j => |score (insideCoeff hm q.coeff) (orderedPrefix o.1 (b.K - W + j)) -
    score (insideCoeff hm q.coeff) (orderedPrefix o.1 b.K)|)
    (mem_range.mpr (show i < 2 * W + 1 by omega))
  have p₂ := le_sup' (fun j => |score (outsideCoeff hm q.coeff) (orderedPrefix o.2 (b.g - W + j)) -
    score (outsideCoeff hm q.coeff) (orderedPrefix o.2 b.g)|)
    (mem_range.mpr (show i' < 2 * W + 1 by omega))
  refine le_trans ?_ (add_le_add p₁ p₂)
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  simp only [score, insideCoeff, outsideCoeff]
  ring

theorem chainDev_second_moment (hm : b.m ≤ a.n) {q : PrecisionScore a.n} {C : ℝ}
    (hq : ScoreFacts b q C) {W : ℕ} (hK : 2 ≤ b.K - W) (hg : 2 ≤ b.g - W)
    (hK' : (b.K + W) + (b.K + W) ≤ b.m) (hg' : (b.g + W) + (b.g + W) ≤ b.N) :
    expectation (univ : Finset (ChainOrders b)) (fun o => (chainDev hm q W o)^2) ≤
      20000 * C^2 * W := by
  have hI := hq.inside
  have hO := hq.outside
  rw [← sum_insideCoeff hm] at hI
  rw [← sum_outsideCoeff hm] at hO
  have h₁ := prefixDev_second_moment hK hK' hI (fun x => hq.step.1 _)
  have h₂ := prefixDev_second_moment hg hg' hO (fun x => hq.step.1 _)
  let F e := (prefixDev (insideCoeff hm q.coeff) b.K W e)^2
  let G e := (prefixDev (outsideCoeff hm q.coeff) b.g W e)^2
  have hF := chain_expectation_mul (b := b) F (fun _ => 1)
  have hG := chain_expectation_mul (b := b) (fun _ => 1) G
  simp only [mul_one, one_mul, expect_const univ_nonempty] at hF hG
  have hle : expectation (univ : Finset (ChainOrders b)) (fun o => (chainDev hm q W o)^2) ≤
      2 * expectation (univ : Finset (ChainOrders b)) (fun o => F o.1) +
      2 * expectation (univ : Finset (ChainOrders b)) (fun o => G o.2) := by
    unfold expectation
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun o _ => ?_) (Nat.cast_nonneg _)
    dsimp only [F, G, chainDev]
    nlinarith [sq_nonneg (prefixDev (insideCoeff hm q.coeff) b.K W o.1 -
      prefixDev (outsideCoeff hm q.coeff) b.g W o.2)]
  rw [hF, hG] at hle
  linarith

end WindowShort
