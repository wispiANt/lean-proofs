module

public import Joined.Long.GroupNoise
public import Joined.PairRoundingCentralEnergy

@[expose] public section

/-! The score of the observed row under the matching noise, uniformly over the stops: check
(3) of §33.5. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

theorem part_energy {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (v : Fin a.n → ℝ) {V : ℝ}
    (h : ∑ x, (v x)^2 ≤ V) :
    (∑ x, (v (rankPairInside b hm x))^2) ≤ V ∧ (∑ x, (v (rankPairOutside b hm x))^2) ≤ V := by
  constructor
  · have hMap : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
      map_orderEmbOfFin_univ _ _
    rw [show (∑ x, (v (rankPairInside b hm x))^2) = ∑ x ∈ initialSegment a.n b.m, (v x)^2 by
      rw [← hMap,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans h
  · have hMap : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
      map_orderEmbOfFin_univ _ _
    rw [show (∑ x, (v (rankPairOutside b hm x))^2) = ∑ x ∈ (initialSegment a.n b.m)ᶜ, (v x)^2 by
      rw [← hMap,sum_map]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans h

theorem part_center {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (v : Fin a.n → ℝ)
    (h : CenteredOnParts b v) :
    (∑ x, v (rankPairInside b hm x)) = 0 ∧ (∑ x, v (rankPairOutside b hm x)) = 0 := by
  have hI : (univ : Row b.m).map (rankPairInside b hm) = initialSegment a.n b.m :=
    map_orderEmbOfFin_univ _ _
  have hO : (univ : Row b.N).map (rankPairOutside b hm) = (initialSegment a.n b.m)ᶜ :=
    map_orderEmbOfFin_univ _ _
  constructor
  · rw [← h.1, ← hI, sum_map]
  · rw [← h.2, ← hO, sum_map]

/-- One part: the change of the score of a prefix in a window is at most twice the central
change plus twice the largest normalized deviation. -/
theorem prefix_change_le {n k W t : ℕ} (hn : 2 * (k + W) ≤ n) (hk : W ≤ k) (h1 : k - W ≤ t)
    (h2 : t ≤ k + W) (hk0 : 0 < k) (d : Fin n → ℝ) (σ o : Equiv.Perm (Fin n)) :
    let B (t : ℕ) := (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ)) * score (fun x => d (σ x) - d x) (orderedPrefix o t)
    |score (fun x => d (σ x) - d x) (orderedPrefix o t)| ≤
      2 * (|score (fun x => d (σ x) - d x) (orderedPrefix o k)| +
        (range (2*W+1)).sup' nonempty_range_add_one fun j => |B (k-W+j) - B k|) := by
  intro B
  set I := (range (2*W+1)).sup' nonempty_range_add_one fun j => |B (k-W+j) - B k| with hI
  have hnt : (0 : ℝ) < ((n-t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  have hnk : (0 : ℝ) < ((n-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hle : ((n-t : ℕ) : ℝ) ≤ 2 * ((n-k : ℕ) : ℝ) := by
    exact_mod_cast (show n - t ≤ 2 * (n - k) by omega)
  have hBk : B k = score (fun x => d (σ x) - d x) (orderedPrefix o k) := by
    simp only [B, div_self hnk.ne', one_mul]
  have hdiff : |B t - B k| ≤ I := by
    have := le_sup' (fun j => |B (k-W+j) - B k|) (mem_range.mpr (show t - (k-W) < 2*W+1 by omega))
    simpa only [show k - W + (t - (k-W)) = t by omega] using this
  have hBt : |B t| ≤ |B k| + I := by
    have := abs_add_le (B k) (B t - B k)
    rw [add_sub_cancel] at this; linarith
  have hs : score (fun x => d (σ x) - d x) (orderedPrefix o t) =
      ((n-t : ℕ) : ℝ) / ((n-k : ℕ) : ℝ) * B t := by
    simp only [B]; field_simp
  rw [hs, abs_mul, abs_of_pos (div_pos hnt hnk), ← hBk]
  exact mul_le_mul ((div_le_iff₀ hnk).mpr hle) hBt (abs_nonneg _) (by norm_num)

set_option maxHeartbeats 1000000 in
theorem score_noise {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} {W : ℕ}
    {R κ c₁ C S : ℝ} (f : PrivateRankTests b M L) (hf : f.Valid) (hb : BoxRoom b W R κ c₁)
    (hC : 0 ≤ C) (hS : 1 ≤ S) (v : Fin a.n → ℝ)
    (hcoef : ∑ x, (v x)^2 ≤ C * (a.r : ℝ) * S^2)
    (hrI : (a.r : ℝ) * ((b.K : ℝ) / b.m) ≤ 2) (hrO : (a.r : ℝ) * ((b.g : ℝ) / b.N) ≤ 2)
    (s : ChainOrders b → ChainOrders b → Fin f.count → ℤ) (hs : ∀ o σ u, |s o σ u| ≤ (W : ℤ)) :
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f (1/(((4 : ℕ) : ℝ)*S^2)) x *
      (score v ((chainOfOrders (pairRoundingRelabel x.1 x.2.2.1)).row (s x.1 x.2.2.1 x.2.2.2)) -
        score v ((chainOfOrders x.1).row (s x.1 x.2.2.1 x.2.2.2)))^2) ≤ 40000 * C := by
  classical
  set p := 1/(((4 : ℕ) : ℝ)*S^2) with hpdef
  have hS2 : 1 ≤ S^2 := by nlinarith only [hS]
  have hp : p ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hm := hb.m_le
  have hin := hb.inner
  have hI := hb.inside
  have hO := hb.outside
  let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
  let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
  obtain ⟨hE₁, hE₂⟩ := part_energy hm v hcoef
  let D {n : ℕ} (d : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n) := d (σ x) - d x
  let B {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (σ : Equiv.Perm (Fin n)) (t : ℕ) (o : Equiv.Perm (Fin n)) :=
    (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ)) * score (D d σ) (orderedPrefix o t)
  let X {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (o σ : Equiv.Perm (Fin n)) := score (D d σ) (orderedPrefix o k)
  let I {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (o σ : Equiv.Perm (Fin n)) :=
    (range (2*W+1)).sup' nonempty_range_add_one fun j => |B d k σ (k-W+j) o - B d k σ k o|
  let T {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (σ : Equiv.Perm (Fin n)) :=
    (𝔼 o : Equiv.Perm (Fin n), (X d k o σ)^2) + 𝔼 o : Equiv.Perm (Fin n), (I d k o σ)^2
  have hScore {n : ℕ} (d : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (U : Row n) :
      score d (U.map π.toEmbedding) - score d U = score (D d π) U := by
    simp only [score, D, sum_map, Equiv.toEmbedding_apply, sum_sub_distrib]
  have hpt (o σ : ChainOrders b) (u : Fin f.count) :
      (score v ((chainOfOrders (pairRoundingRelabel o σ)).row (s o σ u)) -
        score v ((chainOfOrders o).row (s o σ u)))^2 ≤
      16 * (((X d₁ b.K o.1 σ.1)^2 + (I d₁ b.K o.1 σ.1)^2) +
        ((X d₂ b.g o.2 σ.2)^2 + (I d₂ b.g o.2 σ.2)^2)) := by
    have hsu := abs_le.mp (hs o σ u)
    have h1 := prefix_change_le (n := b.m) (k := b.K) (W := W) (t := ((b.K : ℤ) + s o σ u).toNat)
      hI (by omega) (by omega) (by omega) hb.K_pos d₁ σ.1 o.1
    have h2 := prefix_change_le (n := b.N) (k := b.g) (W := W) (t := ((b.g : ℤ) - s o σ u).toNat)
      hO (by omega) (by omega) (by omega) hb.g_pos d₂ σ.2 o.2
    change _ ≤ 2 * (|X d₁ b.K o.1 σ.1| + I d₁ b.K o.1 σ.1) at h1
    change _ ≤ 2 * (|X d₂ b.g o.2 σ.2| + I d₂ b.g o.2 σ.2) at h2
    have he : score v ((chainOfOrders (pairRoundingRelabel o σ)).row (s o σ u)) -
        score v ((chainOfOrders o).row (s o σ u)) =
        score (D d₁ σ.1) (orderedPrefix o.1 ((b.K : ℤ) + s o σ u).toNat) +
        score (D d₂ σ.2) (orderedPrefix o.2 ((b.g : ℤ) - s o σ u).toNat) := by
      rw [chain_score_eq hm, chain_score_eq hm]
      simp only [pairRoundingRelabel, ordered_prefix_relabel]
      rw [← hScore d₁, ← hScore d₂]; ring
    rw [he, ← sq_abs]
    have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
    rw [← sq_abs (X d₁ b.K o.1 σ.1), ← sq_abs (X d₂ b.g o.2 σ.2)]
    generalize |X d₁ b.K o.1 σ.1| = x
    generalize |X d₂ b.g o.2 σ.2| = y
    generalize I d₁ b.K o.1 σ.1 = z
    generalize I d₂ b.g o.2 σ.2 = w
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-w), sq_nonneg (y-z),
      sq_nonneg (y-w), sq_nonneg (z-w)]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x.1 x.2.2.1 x.2.2.2)
    (pair_rounding_weight_nonneg f hf p hp x)).trans ?_
  rw [pair_rounding_product_law f hf p (fun o _ σ =>
    16 * (((X d₁ b.K o.1 σ.1)^2 + (I d₁ b.K o.1 σ.1)^2) +
        ((X d₂ b.g o.2 σ.2)^2 + (I d₂ b.g o.2 σ.2)^2)))]
  dsimp only
  have hin' (σ : Equiv.Perm (Fin b.m)) (τ : Equiv.Perm (Fin b.N)) :
      (𝔼 o : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
        16 * (((X d₁ b.K o σ)^2 + (I d₁ b.K o σ)^2) + ((X d₂ b.g q τ)^2 + (I d₂ b.g q τ)^2))) =
      16 * T d₁ b.K σ + 16 * T d₂ b.g τ := by
    simp only [T, ← mul_expect, expect_add_distrib, expect_const univ_nonempty]; ring
  simp only [hin']
  rw [matching_product_law_add p hp (fun _ σ => 16 * T d₁ b.K σ) (fun _ τ => 16 * T d₂ b.g τ)]
  have hpart (n k : ℕ) (hkW : 2 * W + 2 ≤ k) (hn : 2 * (k + W) ≤ n) (d : Fin n → ℝ)
      (hd : ∑ x, (d x)^2 ≤ C * (a.r : ℝ) * S^2) (hr : (a.r : ℝ) * ((k : ℝ)/n) ≤ 2) :
      (𝔼 π : Equiv.Perm (Fin n), ∑ σ, matchingLabelWeight p π σ * (16 * T d k σ)) ≤ 20000 * C := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hWk : (W : ℝ) ≤ k := by exact_mod_cast (show W ≤ k by omega)
    have h4 : 4 * p * ∑ x, (d x)^2 ≤ C * a.r := by
      refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hp.1)).trans_eq ?_
      rw [hpdef]; have : S ≠ 0 := by linarith
      push_cast; field_simp
    have hbase : (k : ℝ)/n * (4 * p * ∑ x, (d x)^2) ≤ 2 * C := by
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_left hr hC
      linarith
    have hWn : (512 * (W : ℝ)/n) * (4 * p * ∑ x, (d x)^2) ≤ 1024 * C := by
      have h5 : 0 ≤ 4 * p * ∑ x, (d x)^2 :=
        mul_nonneg (mul_nonneg (by norm_num) hp.1) (sum_nonneg fun _ _ => sq_nonneg _)
      have h6 : 512 * (W : ℝ)/n ≤ 512 * ((k : ℝ)/n) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hn0.le
      refine (mul_le_mul_of_nonneg_right h6 h5).trans ?_
      linarith
    refine (expect_le_expect (g := fun _ => 20000 * C) fun π _ => ?_).trans_eq
      (expect_const univ_nonempty _)
    have e1 := matching_order_linear_energy (n := n) (k := k) (by omega) (by omega) d p hp π
    have e2 := matching_order_linear_maximal_energy (n := n) (k := k) (W := W) (by omega) hn d p hp π
    change (∑ σ, matchingLabelWeight p π σ * (𝔼 o : Equiv.Perm (Fin n), (X d k o σ)^2)) ≤ _ at e1
    change (∑ σ, matchingLabelWeight p π σ * (𝔼 o : Equiv.Perm (Fin n), (I d k o σ)^2)) ≤ _ at e2
    have hsplit : ∑ σ, matchingLabelWeight p π σ * (16 * T d k σ) =
        16 * ((∑ σ, matchingLabelWeight p π σ * (𝔼 o : Equiv.Perm (Fin n), (X d k o σ)^2)) +
          ∑ σ, matchingLabelWeight p π σ * (𝔼 o : Equiv.Perm (Fin n), (I d k o σ)^2)) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      simp only [T]; ring
    rw [hsplit]; linarith
  have h1 := hpart b.m b.K hin.1 hI d₁ hE₁ hrI
  have h2 := hpart b.N b.g hin.2 hO d₂ hE₂ hrO
  linarith

/-- Second moment of the central score. -/
theorem central_score_energy {a : Parameters} {b : Split a} {W : ℕ}
    {R κ c₁ C S : ℝ} (hb : BoxRoom b W R κ c₁) (hC : 0 ≤ C) (v : Fin a.n → ℝ)
    (hv : CenteredOnParts b v) (hcoef : ∑ x, (v x)^2 ≤ C * (a.r : ℝ) * S^2)
    (hrI : (a.r : ℝ) * ((b.K : ℝ) / b.m) ≤ 2) (hrO : (a.r : ℝ) * ((b.g : ℝ) / b.N) ≤ 2) :
    𝔼 o : ChainOrders b, (score v ((chainOfOrders o).row 0))^2 ≤ 8 * C * S^2 := by
  have hm := hb.m_le
  have hin := hb.inner
  have hI := hb.inside
  have hO := hb.outside
  let d₁ (x : Fin b.m) := v (rankPairInside b hm x)
  let d₂ (x : Fin b.N) := v (rankPairOutside b hm x)
  obtain ⟨hE₁, hE₂⟩ := part_energy hm v hcoef
  obtain ⟨hC₁, hC₂⟩ := part_center hm v hv
  have hpart (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) (d : Fin n → ℝ) (h0 : ∑ x, d x = 0)
      (hd : ∑ x, (d x)^2 ≤ C * (a.r : ℝ) * S^2) (hr : (a.r : ℝ) * ((k : ℝ)/n) ≤ 2) :
      𝔼 o : Equiv.Perm (Fin n), (score d (orderedPrefix o k))^2 ≤ 2 * C * S^2 := by
    rw [uniform_order_prefix hn (fun U => (score d U)^2)]
    refine (rounding_centered_slice_score_energy hk hn d h0).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ C * S^2 by positivity)
    linarith
  have h1 := hpart b.m b.K (by omega) (by omega) d₁ hC₁ hE₁ hrI
  have h2 := hpart b.N b.g (by omega) (by omega) d₂ hC₂ hE₂ hrO
  have he (o : ChainOrders b) : (score v ((chainOfOrders o).row 0))^2 ≤
      2 * (score d₁ (orderedPrefix o.1 b.K))^2 + 2 * (score d₂ (orderedPrefix o.2 b.g))^2 := by
    rw [chain_score_eq hm]
    simp only [Int.add_zero, Int.sub_zero, Int.toNat_natCast]
    nlinarith only [sq_nonneg (score d₁ (orderedPrefix o.1 b.K) - score d₂ (orderedPrefix o.2 b.g))]
  refine (expect_le_expect fun o _ => he o).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
  linarith

end WindowLong
