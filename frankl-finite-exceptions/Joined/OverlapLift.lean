module

public import Joined.OverlapDense
public import Joined.OverlapTransport

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private noncomputable def embeddedRowWeight {d m : ℕ} (k : ℕ)
    (z : Equiv.Perm (Fin m) × Finset (Fin d)) : ℝ :=
  uniformRankWeight d k z.2 / Fintype.card (Equiv.Perm (Fin m))

private theorem embedded_row_sum_eq_expect {d m k : ℕ}
    (f : Equiv.Perm (Fin m) × Finset (Fin d) → ℝ) :
    (∑ z, embeddedRowWeight k z * f z) =
      𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k, f (e,U) := by
  rw [Fintype.sum_prod_type,expect_eq_sum_div_card,card_univ,sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [← uniform_rank_sum, sum_div]
  exact sum_congr rfl fun U _ => by unfold embeddedRowWeight; ring

private noncomputable def conditionalEmbeddedRow {d m : ℕ} (ι : Fin d ↪ Fin m)
    (k : ℕ) (X : Finset (Fin m)) (z : Equiv.Perm (Fin m) × Finset (Fin d)) : ℝ :=
  if permutedRowEmbedding ι z.1 z.2 = X then embeddedRowWeight k z / uniformRankWeight m k X else 0

private theorem rank_weight_nonneg (m k : ℕ) (X : Finset (Fin m)) :
    0 ≤ uniformRankWeight m k X := by unfold uniformRankWeight; split_ifs <;> positivity

private theorem conditional_embedded_nonneg {d m : ℕ} (ι : Fin d ↪ Fin m)
    (k : ℕ) (X : Finset (Fin m)) (z : Equiv.Perm (Fin m) × Finset (Fin d)) :
    0 ≤ conditionalEmbeddedRow ι k X z := by
  unfold conditionalEmbeddedRow
  split_ifs
  · exact div_nonneg (div_nonneg (rank_weight_nonneg d k z.2) (by positivity))
      (rank_weight_nonneg m k X)
  · exact le_rfl

private theorem conditional_embedded_sum_le_one {d m : ℕ} (ι : Fin d ↪ Fin m)
    (k : ℕ) (hk : k ≤ d) (hkm : k ≤ m) (X : Finset (Fin m)) :
    (∑ z, conditionalEmbeddedRow ι k X z) ≤ 1 := by
  classical
  by_cases hx : X.card = k
  · have he : (∑ z, conditionalEmbeddedRow ι k X z) =
        (∑ z, embeddedRowWeight k z * (if permutedRowEmbedding ι z.1 z.2 = X then 1 else 0)) /
          uniformRankWeight m k X := by
      rw [sum_div]
      exact sum_congr rfl fun z _ => by unfold conditionalEmbeddedRow; split_ifs <;> simp
    rw [he, embedded_row_sum_eq_expect]
    rw [permuted_rank_expect ι hk hkm (fun U => if U = X then (1 : ℝ) else 0)]
    have hX' : X ∈ (univ : Finset (Fin m)).powersetCard k := mem_powersetCard.mpr ⟨subset_univ _,hx⟩
    have hN : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
    simp [expect_eq_sum_div_card, hX', card_powersetCard, uniformRankWeight, hx, hN]
  · simp [conditionalEmbeddedRow,uniformRankWeight,hx]

private theorem conditional_embedded_marginal {d m : ℕ} (ι : Fin d ↪ Fin m)
    (k : ℕ) (hkm : k ≤ m) (z : Equiv.Perm (Fin m) × Finset (Fin d)) :
    (∑ X, uniformRankWeight m k X * conditionalEmbeddedRow ι k X z) = embeddedRowWeight k z := by
  classical
  by_cases hz : z.2.card = k
  · let E := permutedRowEmbedding ι z.1 z.2
    have hE : E.card = k := by simp [E,permutedRowEmbedding,hz]
    have hN : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
    have hw : uniformRankWeight m k E ≠ 0 := by simp [uniformRankWeight,hE,hN]
    have he (X : Finset (Fin m)) : uniformRankWeight m k X * conditionalEmbeddedRow ι k X z =
        if E = X then embeddedRowWeight k z else 0 := by
      by_cases hX : E = X
      · subst X
        change uniformRankWeight m k E * (if E = E then _ else _) = _
        rw [if_pos rfl]
        calc
          _ = embeddedRowWeight k z * (uniformRankWeight m k E / uniformRankWeight m k E) := by ring
          _ = _ := by rw [div_self hw, mul_one, if_pos rfl]
      · simp [conditionalEmbeddedRow,E,hX]
    simp_rw [he]
    simp
  · simp [embeddedRowWeight,uniformRankWeight,conditionalEmbeddedRow,hz]

private theorem embedded_row_average_operator {d m k l j : ℕ} (ι : Fin d ↪ Fin m)
    (hk : k ≤ d) (hkm : k ≤ m) (hj : (overlapOrbit d k l j).Nonempty)
    (f : Finset (Fin m) → ℝ) (X : Finset (Fin m)) (hX : X.card = k) :
    (∑ z, conditionalEmbeddedRow ι k X z *
        (𝔼 Y ∈ rowOverlapSlice l j z.2, f (permutedRowEmbedding ι z.1 Y))) =
      𝔼 Y ∈ rowOverlapSlice l j X, f Y := by
  classical
  let g (z : Equiv.Perm (Fin m) × Finset (Fin d)) :=
    𝔼 Y ∈ rowOverlapSlice l j z.2, f (permutedRowEmbedding ι z.1 Y)
  have he (z) : conditionalEmbeddedRow ι k X z * g z =
      (embeddedRowWeight k z * (if permutedRowEmbedding ι z.1 z.2 = X then g z else 0)) /
        uniformRankWeight m k X := by
    unfold conditionalEmbeddedRow
    split_ifs <;> simp [mul_div_assoc,div_mul_eq_mul_div]
  change (∑ z, conditionalEmbeddedRow ι k X z * g z) = _
  simp_rw [he]
  rw [← sum_div, embedded_row_sum_eq_expect]
  change ((𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
    if permutedRowEmbedding ι e U = X then
      (𝔼 V ∈ rowOverlapSlice l j U, f (permutedRowEmbedding ι e V)) else 0) /
    uniformRankWeight m k X) = _
  rw [overlap_orbit_transport_conditioned ι hk hkm hj f X hX, uniformRankWeight, ite_eq_left hX]
  have hN : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
  field_simp

theorem weighted_pnorm_pow {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {p : ℝ} (hp : 0 < p) (f : Ω → ℝ) :
    (weightedPNorm μ p f)^p = ∑ x, μ x * |f x|^p := by
  unfold weightedPNorm
  rw [← Real.rpow_mul (sum_nonneg (fun x _ => mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _))),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Restrict to a fixed smaller population, uniformly relabel it in the
ambient population, and use Jensen on the conditional average. -/
theorem lift_dense_overlap_pnorm {d m k l : ℕ} (ι : Fin d ↪ Fin m)
    (hk : 0 < k) (hl : 0 < l) (hkl : k+l ≤ d) (hkm : k ≤ m) (hlm : l ≤ m)
    {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hlocal : ∀ f : Finset (Fin d) → ℝ, weightedPNorm (uniformRankWeight d k) p (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      C * weightedPNorm (uniformRankWeight d l) p f)
    (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) p (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      C * weightedPNorm (uniformRankWeight m l) p f := by
  classical
  let g (j : ℕ) (z : Equiv.Perm (Fin m) × Finset (Fin d)) :=
    𝔼 Y ∈ rowOverlapSlice l j z.2, f (permutedRowEmbedding ι z.1 Y)
  let A (X : Finset (Fin m)) :=
    (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)
  let B (z : Equiv.Perm (Fin m) × Finset (Fin d)) := g 1 z - g 0 z
  have he : weightedPNorm (uniformRankWeight m k) p A =
      weightedPNorm (uniformRankWeight m k) p (fun X => ∑ z, conditionalEmbeddedRow ι k X z * B z) := by
    unfold weightedPNorm
    congr 1
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : X.card = k
    · have he0 := embedded_row_average_operator ι (by omega : k ≤ d) hkm
        (orbit_zero_nonempty hkl) f X hX
      have he1 := embedded_row_average_operator ι (by omega : k ≤ d) hkm
        (orbit_one_nonempty hk hl hkl) f X hX
      change uniformRankWeight m k X * |A X|^p =
        uniformRankWeight m k X * |∑ z, conditionalEmbeddedRow ι k X z * B z|^p
      simp only [B,mul_sub,sum_sub_distrib]
      rw [he0,he1]
    · simp [uniformRankWeight,hX]
  rw [he]
  refine (weighted_submarkov_pnorm hp _ _ (rank_weight_nonneg m k) _
    (conditional_embedded_nonneg ι k)
    (conditional_embedded_sum_le_one ι k (by omega) hkm)
    (fun z => (conditional_embedded_marginal ι k hkm z).le) B).trans ?_
  have hp' : 0 < p := by linarith
  have hrow (e : Equiv.Perm (Fin m)) :
      (∑ U, uniformRankWeight d k U * |B (e,U)|^p) ≤
        C^p * (∑ V, uniformRankWeight d l V * |f (permutedRowEmbedding ι e V)|^p) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun X _ =>
      mul_nonneg (rank_weight_nonneg d k X) (Real.rpow_nonneg (abs_nonneg _) _)) _)
      (hlocal (fun V => f (permutedRowEmbedding ι e V))) hp'.le
    change (weightedPNorm (uniformRankWeight d k) p (fun U => B (e,U)))^p ≤
      (C * weightedPNorm (uniformRankWeight d l) p (fun V => f (permutedRowEmbedding ι e V)))^p at h
    have hR : 0 ≤ weightedPNorm (uniformRankWeight d l) p
        (fun V => f (permutedRowEmbedding ι e V)) := Real.rpow_nonneg (sum_nonneg fun Y _ =>
        mul_nonneg (rank_weight_nonneg d l Y) (Real.rpow_nonneg (abs_nonneg _) _)) _
    rw [weighted_pnorm_pow _ (rank_weight_nonneg d k) hp', Real.mul_rpow hC hR,
      weighted_pnorm_pow _ (rank_weight_nonneg d l) hp'] at h
    exact h
  let N := ∑ Y, uniformRankWeight m l Y * |f Y|^p
  let M := ∑ z, embeddedRowWeight k z * |B z|^p
  have hM : 0 ≤ M := sum_nonneg fun z _ => mul_nonneg
    (div_nonneg (rank_weight_nonneg d k z.2) (by positivity)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hN : 0 ≤ N := sum_nonneg fun Y _ => mul_nonneg
    (rank_weight_nonneg m l Y) (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound : M ≤ C^p * N := by
    unfold M
    rw [embedded_row_sum_eq_expect]
    calc
      _ ≤ 𝔼 e : Equiv.Perm (Fin m),
          C^p * 𝔼 V ∈ (univ : Finset (Fin d)).powersetCard l, |f (permutedRowEmbedding ι e V)|^p :=
        expect_le_expect fun e _ => by
          rw [← uniform_rank_sum,← uniform_rank_sum]
          exact hrow e
      _ = _ := by
        rw [← mul_expect, permuted_rank_expect ι (by omega) hlm (fun Y => |f Y|^p), ← uniform_rank_sum]
  change M^(1/p) ≤ C*N^(1/p)
  refine (Real.rpow_le_rpow hM hbound (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) hN, ← Real.rpow_mul hC,
    mul_one_div_cancel hp'.ne',Real.rpow_one]

/-- The one-overlap bound on the original population at the fixed exponent
strictly larger than two. -/
theorem overlap_pnorm_gain {m k l : ℕ} (hkl : k ≤ 6*l) (hlk : l ≤ 6*k)
    (hsize : 5*(k+l) ≤ 4*m) (hsum : 7000 ≤ k+l) (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) (256/127) (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      (1000000 / ((k : ℝ)+l)) * weightedPNorm (uniformRankWeight m l) (256/127) f := by
  let d := k+l+(k+l)/5
  have hd : d ≤ m := by unfold d; omega
  exact lift_dense_overlap_pnorm (Fin.castLEEmb hd) (by omega) (by omega)
    (by unfold d; omega) (by omega) (by omega) (by positivity) (by norm_num)
    (overlap_canonical_population_gain (by omega) (by omega) hkl hlk d rfl) f

end WindowSlices
