module

public import Joined.Long.LocalMass
public import Joined.Long.StopLimit
public import Joined.Short.ChainMax

@[expose] public section

/-! The normalized score at the stop tends to zero in probability (§33.5). This is the condition
`score_small` of `TrialStop`. -/

open Finset Filter Window WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowLong

theorem prefix_near_center {n : ℕ} (c : Fin n → ℝ) {k W j : ℕ} (h1 : j ≤ k + W) (h2 : k ≤ j + W)
    (hW : W ≤ k) (e : Equiv.Perm (Fin n)) :
    |score c (orderedPrefix e j)| ≤ |score c (orderedPrefix e k)| + prefixDev c k W e := by
  have h := le_sup' (fun j => |score c (orderedPrefix e (k - W + j)) - score c (orderedPrefix e k)|)
    (mem_range.mpr (show j - (k - W) < 2 * W + 1 by omega))
  rw [show k - W + (j - (k - W)) = j by omega] at h
  have h3 := abs_sub_abs_le_abs_sub (score c (orderedPrefix e j)) (score c (orderedPrefix e k))
  unfold prefixDev
  linarith

/-- Second moment of a centered prefix sum in terms of the energy. -/
theorem prefix_energy {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    𝔼 e : Equiv.Perm (Fin n), (score c (orderedPrefix e k))^2 ≤ (k : ℝ) / n * ∑ x, (c x)^2 := by
  rw [uniform_order_prefix hkn fun X => (score c X)^2]
  have h := centered_slice_second_moment (univ : Finset (Fin n)) c hk (by simpa using hkn) hc
  have h0 : (0:ℝ) < (Window.slice n k).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hkn))
  rw [expect_eq_sum_div_card, div_le_iff₀ h0]
  rw [card_univ, Fintype.card_fin] at h
  refine h.trans_eq ?_
  unfold Window.slice
  ring

/-- Second moment of a bound for all prefixes of size within `W` of `k`. -/
theorem prefix_bound_moment {n k W : ℕ} (hk : 2 ≤ k - W) (hL : (k + W) + (k + W) ≤ n)
    {c : Fin n → ℝ} (hc : ∑ x, c x = 0) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    𝔼 e : Equiv.Perm (Fin n), (|score c (orderedPrefix e k)| + prefixDev c k W e)^2 ≤
      2 * ((k : ℝ) / n * ∑ x, (c x)^2) + 10000 * C^2 * W := by
  have h1 := prefix_energy (show 2 ≤ k by omega) (show k ≤ n by omega) hc
  have h2 := prefixDev_second_moment hk hL hc hC
  have h3 : 𝔼 e : Equiv.Perm (Fin n), (|score c (orderedPrefix e k)| + prefixDev c k W e)^2 ≤
      𝔼 e : Equiv.Perm (Fin n), (2 * (score c (orderedPrefix e k))^2 + 2 * (prefixDev c k W e)^2) :=
    expect_le_expect fun e _ => by
      nlinarith only [sq_nonneg (|score c (orderedPrefix e k)| - prefixDev c k W e),
        sq_abs (score c (orderedPrefix e k))]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at h3
  linarith

theorem centered_inner {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) {c : Fin a.n → ℝ}
    (h : CenteredOnParts b c) : ∑ x, innerCoeff b hm c x = 0 ∧ ∑ x, outerCoeff b hm c x = 0 := by
  constructor
  · refine Eq.trans ?_ h.1
    rw [← map_orderEmbOfFin_univ (initialSegment a.n b.m) (card_initialSegment hm), sum_map]
    rfl
  · refine Eq.trans ?_ h.2
    rw [← map_orderEmbOfFin_univ (initialSegment a.n b.m)ᶜ (by
      rw [card_compl, Fintype.card_fin, card_initialSegment hm]; rfl : _ = b.N), sum_map]
    rfl

theorem inner_square_le {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) :
    ∑ x, (innerCoeff b hm c x)^2 ≤ ∑ x, (c x)^2 ∧ ∑ x, (outerCoeff b hm c x)^2 ≤ ∑ x, (c x)^2 := by
  constructor
  · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.map (rankPairInside b hm))) fun _ _ _ => sq_nonneg _)
    rw [sum_map]; rfl
  · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.map (rankPairOutside b hm))) fun _ _ _ => sq_nonneg _)
    rw [sum_map]; rfl

open Classical in
/-- Chebyshev for the score at the stop, with a maximal bound over all offsets up to `H`. -/
theorem stop_score_tail {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) {c : Fin a.n → ℝ}
    (hc : CenteredOnParts b c) {C E P : ℝ} (hC : ∀ x, |c x| ≤ C) (hP : 0 < P) {H : ℕ}
    (hK : 2 ≤ b.K - H) (hg : 2 ≤ b.g - H) (hm' : (b.K + H) + (b.K + H) ≤ b.m)
    (hN : (b.g + H) + (b.g + H) ≤ b.N) (hE : ((b.K : ℝ) / b.m) * ∑ x, (c x)^2 ≤ E)
    (hE' : ((b.g : ℝ) / b.N) * ∑ x, (c x)^2 ≤ E) (T : ChainOrders b → ℤ)
    (hT : ∀ o, |T o| ≤ (H : ℤ)) :
    𝔼 o : ChainOrders b, (if 1/2 < |score c ((chainOfOrders o).row (T o)) / P| then (1:ℝ) else 0) ≤
      4 * (8 * E + 40000 * C^2 * H) / P^2 := by
  obtain ⟨hI, hO⟩ := centered_inner b hm hc
  obtain ⟨sI, sO⟩ := inner_square_le b hm c
  let A (e : Equiv.Perm (Fin b.m)) := |score (innerCoeff b hm c) (orderedPrefix e b.K)| +
    prefixDev (innerCoeff b hm c) b.K H e
  let B (e : Equiv.Perm (Fin b.N)) := |score (outerCoeff b hm c) (orderedPrefix e b.g)| +
    prefixDev (outerCoeff b hm c) b.g H e
  have mA : 𝔼 e, (A e)^2 ≤ 2 * E + 10000 * C^2 * H :=
    (prefix_bound_moment hK hm' hI fun x => hC _).trans (by
      linarith [mul_le_mul_of_nonneg_left sI (show (0:ℝ) ≤ (b.K:ℝ) / b.m by positivity)])
  have mB : 𝔼 e, (B e)^2 ≤ 2 * E + 10000 * C^2 * H :=
    (prefix_bound_moment hg hN hO fun x => hC _).trans (by
      linarith [mul_le_mul_of_nonneg_left sO (show (0:ℝ) ≤ (b.g:ℝ) / b.N by positivity)])
  have hpt (o : ChainOrders b) :
      (if 1/2 < |score c ((chainOfOrders o).row (T o)) / P| then (1:ℝ) else 0) ≤
        4 / P^2 * (2 * (A o.1)^2 + 2 * (B o.2)^2) := by
    split_ifs with h
    swap
    · positivity
    have ht := abs_le.mp (hT o)
    rw [chain_row_as_rank_pair hm, score_rank_pair, abs_div, abs_of_pos hP, lt_div_iff₀ hP] at h
    have p1 := prefix_near_center (innerCoeff b hm c) (k := b.K) (W := H)
      (j := ((b.K : ℤ) + T o).toNat) (by omega) (by omega) (by omega) o.1
    have p2 := prefix_near_center (outerCoeff b hm c) (k := b.g) (W := H)
      (j := ((b.g : ℤ) - T o).toNat) (by omega) (by omega) (by omega) o.2
    have h2 : 1/2 * P < A o.1 + B o.2 :=
      h.trans_le ((abs_add_le _ _).trans (add_le_add p1 p2))
    have h3 : (1/2 * P)^2 ≤ (A o.1 + B o.2)^2 := pow_le_pow_left₀ (by positivity) h2.le 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [h3, sq_nonneg (A o.1 - B o.2)]
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  have hprod (F : Equiv.Perm (Fin b.m) → ℝ) (G : Equiv.Perm (Fin b.N) → ℝ) :
      𝔼 o : ChainOrders b, (2 * F o.1 + 2 * G o.2) = 2 * 𝔼 e, F e + 2 * 𝔼 e, G e := by
    rw [← univ_product_univ, expect_product]
    simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
  rw [← mul_expect, hprod (fun e => (A e)^2) (fun e => (B e)^2), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg P)
  linarith

/-- **x_T tends to zero in probability**, from the energy bound and the sizes. -/
theorem stop_score_small {D : CutoffExperiment} {u₀ : (i : ℕ) → Fin (D.tests i).count}
    {c₁ C : ℝ} {S R : ℕ → ℝ} {H : ℕ → ℕ} (hD : D.Valid c₁) (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hone : ∀ᶠ i in atTop, ∀ u, u = u₀ i) (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (hcoeff : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C)
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2)
    (hbd : ∀ᶠ i in atTop, ∀ o u, |(D.tests i).cutoff o u| ≤ (H i : ℤ))
    (hH : ∀ᶠ i in atTop, (H i : ℝ) ≤ R i) :
    Tendsto (fun i => (D.tests i).average fun o u =>
      if 1/2 < |score (D.coeff i) ((chainOfOrders o).row ((D.tests i).cutoff o u)) / (D.b i).P|
        then 1 else 0) atTop (𝓝 0) := by
  classical
  have hsq := hrate.square
  have hlim : Tendsto (fun i => (64 * C + 160000 * C^2) * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hsq.const_mul (64 * C + 160000 * C^2)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hD.valid] with i hv
    exact average_nonneg _ hv _ fun _ _ => by split_ifs <;> norm_num
  have hRK : ∀ᶠ i in atTop, R i / Real.sqrt (D.b i).K < min (1/4) (c₁/4) :=
    hrate.small.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [hD.valid, hone, hD.size, hD.rate, hD.centered, hcoeff, henergy, hbd, hH,
    hrate.one_le, hRK, hD.central.eventually_ge_atTop (max 16 (16 / c₁))]
    with i hv h1 hs hr hcen hco hen hb hHR hSR hsmall hKbig
  have hK16 : (16:ℝ) ≤ (D.b i).K := (le_max_left _ _).trans hKbig
  have hKc : 16 ≤ c₁ * (D.b i).K := by
    have := (le_max_right _ _).trans hKbig
    rwa [div_le_iff₀ hc₁, mul_comm] at this
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  have hsK : Real.sqrt (D.b i).K ≤ (D.b i).K :=
    Real.sqrt_le_iff.mpr ⟨hK0.le, by nlinarith only [hK16]⟩
  have hs0 : 0 < Real.sqrt (D.b i).K := Real.sqrt_pos.mpr hK0
  rw [lt_min_iff, div_lt_iff₀ hs0, div_lt_iff₀ hs0] at hsmall
  have hH4 : 4 * (H i : ℝ) ≤ (D.b i).K := by linarith [hsmall.1]
  have hHg : 4 * (H i : ℝ) ≤ (D.b i).g := by
    have := mul_le_mul_of_nonneg_left hsK (show 0 ≤ c₁ / 4 by positivity)
    linarith [hsmall.2, hs.2.1]
  have hg16 : (16:ℝ) ≤ (D.b i).g := hKc.trans hs.2.1
  have n1 : 4 * H i ≤ (D.b i).K := by exact_mod_cast hH4
  have n2 : 4 * H i ≤ (D.b i).g := by exact_mod_cast hHg
  have n3 : 16 ≤ (D.b i).K := by exact_mod_cast hK16
  have n4 : 16 ≤ (D.b i).g := by exact_mod_cast hg16
  obtain ⟨s1, -, s3, s4⟩ := hs
  have hP : 0 < (D.b i).P := hs0
  have hP2 : (D.b i).P^2 = (D.b i).K := Real.sq_sqrt hK0.le
  have hen' {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ((D.a i).r : ℝ) * ρ ≤ 2) :
      ρ * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hen hρ).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hC (sq_nonneg (S i)))]
  rw [average_single _ hv h1]
  refine (stop_score_tail (D.b i) s1 hcen hco hP (by omega) (by omega) (by omega) (by omega)
    (hen' (by positivity) hr.1.2) (hen' (by positivity) hr.2.2) _ fun o => hb o _).trans ?_
  rw [hP2, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hK0.le
  have q1 : (S i)^2 ≤ (R i)^2 := pow_le_pow_left₀ (by linarith [hSR.1]) hSR.2 2
  have q2 : (H i : ℝ) ≤ (R i)^2 := hHR.trans (by nlinarith only [hSR.1, hSR.2])
  nlinarith only [mul_le_mul_of_nonneg_left q1 hC, mul_le_mul_of_nonneg_left q2 (sq_nonneg C)]

end WindowLong
