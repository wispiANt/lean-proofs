module

public import Joined.Long.PartEstimate
public import Joined.Long.StopRecovery

@[expose] public section

/-! The local mass of §33.5 against its Gaussian value `d (x)`, for one order and all offsets.
The error depends on the order only through a bound `D` for the partial sums of the
coefficients and of their centered squares. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- `d (x) = E χ ((1 - a₀) x + τ G)`. -/
noncomputable def localLimit (χ : ℝ → ℝ) (a₀ τ x : ℝ) : ℝ :=
  gaussianMean τ fun t => χ ((1 - a₀) * x + t)

/-- A smooth cutoff, up to the factor `A`. -/
structure SmoothCut (χ : ℝ → ℝ) (A : ℝ) : Prop where
  pos : 0 < A
  smooth : SmoothTest fun x => χ x / A
  lip : LipschitzWith 1 fun x => χ x / A

variable {a : Parameters} (b : Split a)

/-- The coefficients on the inside labels. -/
noncomputable def innerCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (x : Fin b.m) : ℝ :=
  c (rankPairInside b hm x)

/-- The coefficients on the outside labels. -/
noncomputable def outerCoeff (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (x : Fin b.N) : ℝ :=
  c (rankPairOutside b hm x)

theorem score_rank_pair (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (Y : Row b.m × Row b.N) :
    score c (rankPairRow b hm Y) = score (innerCoeff b hm c) Y.1 + score (outerCoeff b hm c) Y.2 := by
  classical
  have h : Disjoint (Y.1.map (rankPairInside b hm)) (Y.2.map (rankPairOutside b hm)) := by
    have h1 := rankPairRow_disjoint_iff b hm (Y.1, ∅) (∅, Y.2)
    simp only [rankPairRow, map_empty, union_empty, empty_union, PartDisjoint] at h1
    exact h1.mpr ⟨disjoint_empty_right _, disjoint_empty_left _⟩
  unfold rankPairRow score
  rw [sum_union h, sum_map, sum_map]
  rfl

theorem avoiding_powerset {n k : ℕ} (V : Row n) :
    hiddenPartRows .avoids k V = Vᶜ.powersetCard k := by
  ext Y
  simp only [hiddenPartRows, mem_filter, Window.slice, mem_powersetCard, subset_univ, true_and,
    subset_compl_iff_disjoint_left]
  exact and_comm

/-- The variance of the Gaussian value. -/
noncomputable def localVariance (cI : Fin b.m → ℝ) (cO : Fin b.N → ℝ) (P : ℝ) : ℝ :=
  centralFactor b.m b.K * meanSquare cI / P^2 + centralFactor b.N b.g * meanSquare cO / P^2

/-- The error of the local mass. `D` bounds the partial sums, `L` the offsets and `C₀` is the
constant of the smooth comparison. -/
noncomputable def massError (θ θ' C C₀ P D : ℝ) (L : ℕ) : ℝ :=
  C₀ * ((4 * C * b.K * θ / P^3 + θ / P^2) + (4 * C * b.g * θ' / P^3 + θ' / P^2)) +
    (L / b.K + L / b.g + |(b.K : ℝ) / ((b.m : ℝ) - b.K) - b.g / ((b.N : ℝ) - b.g)|) * (D / P) +
    ((3 * (L + 1) * θ + D + D^2 / b.K) / P^2 + (3 * (L + 1) * θ' + D + D^2 / b.g) / P^2) / 2

theorem local_mass_error : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (c : Fin a.n → ℝ) {P C A D : ℝ} {χ : ℝ → ℝ} {L : ℕ} (o : ChainOrders b) (i l : ℤ),
    SmoothCut χ A → 0 < P → (∀ x, |c x| ≤ C) →
    (∑ x, innerCoeff b hm c x = 0) → (∑ x, outerCoeff b hm c x = 0) →
    PartRoom b.m b.K ((b.K : ℤ) + l).toNat ((b.K : ℤ) + i).toNat L →
    PartRoom b.N b.g ((b.g : ℤ) - l).toNat ((b.g : ℤ) - i).toNat L →
    |score (innerCoeff b hm c) (orderedPrefix o.1 ((b.K : ℤ) + i).toNat)| ≤ D →
    |score (outerCoeff b hm c) (orderedPrefix o.2 ((b.g : ℤ) - i).toNat)| ≤ D →
    |squareDev (innerCoeff b hm c) (orderedPrefix o.1 ((b.K : ℤ) + i).toNat)| ≤ D →
    |squareDev (outerCoeff b hm c) (orderedPrefix o.2 ((b.g : ℤ) - i).toNat)| ≤ D →
      |localMass b hm c P χ o i l - localLimit χ ((b.K : ℝ) / ((b.m : ℝ) - b.K))
          (Real.sqrt (localVariance b (innerCoeff b hm c) (outerCoeff b hm c) P))
          (score c ((chainOfOrders o).row i) / P)| ≤
        A * massError b (meanSquare (innerCoeff b hm c)) (meanSquare (outerCoeff b hm c)) C C₀ P D L := by
  obtain ⟨C₀, hC₀, H⟩ := two_parts_gaussian
  refine ⟨C₀, hC₀, ?_⟩
  intro a b hm c P C A D χ L o i l hχ hP hC hI hO rI rO d1 d2 d3 d4
  have hA := hχ.pos
  set cI := innerCoeff b hm c
  set cO := outerCoeff b hm c
  set k := ((b.K : ℤ) + l).toNat
  set k' := ((b.g : ℤ) - l).toNat
  set V := orderedPrefix o.1 ((b.K : ℤ) + i).toNat with hV
  set W := orderedPrefix o.2 ((b.g : ℤ) - i).toNat with hW
  set x := score c ((chainOfOrders o).row i) / P with hx
  set a₀ := (b.K : ℝ) / ((b.m : ℝ) - b.K) with ha₀
  set a₁ := (b.g : ℝ) / ((b.N : ℝ) - b.g) with ha₁
  have cV : V.card = ((b.K : ℤ) + i).toNat := prefix_permutation_card _ (by
    have := rI.observed.1; have := rI.small; have := rI.large; have := rI.K_pos; omega)
  have cW : W.card = ((b.g : ℤ) - i).toNat := prefix_permutation_card _ (by
    have := rO.observed.1; have := rO.small; have := rO.large; have := rO.K_pos; omega)
  have hxe : x = score cI V / P + score cO W / P := by
    rw [hx, chain_row_as_rank_pair hm, score_rank_pair, add_div]
  have hK : (0:ℝ) < b.K := by linarith [rI.real.1]
  have hg : (0:ℝ) < b.g := by linarith [rO.real.1]
  have hv : 0 ≤ localVariance b cI cO P := by
    have q1 : 0 ≤ centralFactor b.m b.K := by
      have := rI.real.2.1
      exact div_nonneg (mul_nonneg hK.le (by linarith)) (by linarith)
    have q2 : 0 ≤ centralFactor b.N b.g := by
      have := rO.real.2.1
      exact div_nonneg (mul_nonneg hg.le (by linarith)) (by linarith)
    have q3 := mean_square_nonneg (c := cI)
    have q4 := mean_square_nonneg (c := cO)
    unfold localVariance; positivity
  have key := H Vᶜ Wᶜ k k' (by
      rw [card_compl, Fintype.card_fin, cV]
      have := rI.observed.1; have := rI.small; have := rI.large; have := rI.sample.1; omega) (by
      rw [card_compl, Fintype.card_fin, cW]
      have := rO.observed.1; have := rO.small; have := rO.large; have := rO.sample.1; omega)
    (fun y => cI y / P) (fun y => cO y / P) (fun y => χ y / A) hχ.smooth hχ.lip x ((1 - a₀) * x)
    (Real.sqrt (localVariance b cI cO P)) (Real.sqrt_nonneg _)
  have e1 : 𝔼 Y ∈ Vᶜ.powersetCard k, 𝔼 Y' ∈ Wᶜ.powersetCard k',
      χ (x + (∑ y ∈ Y, cI y / P + ∑ y ∈ Y', cO y / P)) / A = localMass b hm c P χ o i l / A := by
    unfold localMass secondRows
    rw [avoiding_powerset, avoiding_powerset, expect_product, expect_div]
    refine expect_congr rfl fun Y _ => ?_
    rw [expect_div]
    refine expect_congr rfl fun Y' _ => ?_
    rw [secondRow, score_rank_pair, add_div, ← sum_div, ← sum_div]
    rfl
  have e2 : gaussianMean (Real.sqrt (localVariance b cI cO P)) (fun t => χ ((1 - a₀) * x + t) / A) =
      localLimit χ a₀ (Real.sqrt (localVariance b cI cO P)) x / A := by
    unfold localLimit gaussianMean
    exact MeasureTheory.integral_div _ _
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA, Real.sq_sqrt hv] at key
  refine key.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  unfold massError
  have hD : 0 ≤ D := (abs_nonneg _).trans d1
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add (part_error rI cV hI hP fun y => hC _)
      (part_error rO cW hO hP fun y => hC _)) hC₀.le
  · have m1 := part_mean (P := P) rI cV hI
    have m2 := part_mean (P := P) rO cW hO
    have s1 : |score cI V / P| ≤ D / P := by
      rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right d1 hP.le
    have s2 : |score cO W / P| ≤ D / P := by
      rw [abs_div, abs_of_pos hP]; exact div_le_div_of_nonneg_right d2 hP.le
    rw [show x + k * popMean Vᶜ (fun y => cI y / P) + k' * popMean Wᶜ (fun y => cO y / P) - (1 - a₀) * x =
      (k * popMean Vᶜ (fun y => cI y / P) + a₀ * (score cI V / P)) +
      (k' * popMean Wᶜ (fun y => cO y / P) + a₁ * (score cO W / P)) +
      (a₀ - a₁) * (score cO W / P) by rw [hxe]; ring, add_mul, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact m1.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
    · exact m2.trans (mul_le_mul_of_nonneg_left s2 (by positivity))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left s2 (abs_nonneg _)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have v1 := part_variance (P := P) rI cV hI
    have v2 := part_variance (P := P) rO cW hO
    rw [show sampleFactor (Vᶜ).card k * popSquare Vᶜ (fun y => cI y / P) +
      sampleFactor (Wᶜ).card k' * popSquare Wᶜ (fun y => cO y / P) - localVariance b cI cO P =
      (sampleFactor (Vᶜ).card k * popSquare Vᶜ (fun y => cI y / P) -
        centralFactor b.m b.K * meanSquare cI / P^2) +
      (sampleFactor (Wᶜ).card k' * popSquare Wᶜ (fun y => cO y / P) -
        centralFactor b.N b.g * meanSquare cO / P^2) by unfold localVariance; ring]
    have sq {s : ℝ} (h : |s| ≤ D) : s^2 ≤ D^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    refine (abs_add_le _ _).trans (add_le_add (v1.trans ?_) (v2.trans ?_)) <;>
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg P) <;> refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact d3
    · exact div_le_div_of_nonneg_right (sq d1) hK.le
    · exact d4
    · exact div_le_div_of_nonneg_right (sq d2) hg.le

end WindowLong
