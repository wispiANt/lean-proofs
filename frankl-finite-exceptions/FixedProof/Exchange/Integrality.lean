module

public import FixedProof.Exchange.Maximal
public import FixedProof.Exchange.OrientedSide

@[expose] public section

/-! Lemma 45 with no logarithmic size condition. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

set_option maxHeartbeats 1200000 in
theorem lemma45 {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {m N L : ℕ} {K E : ℤ} {h D : ℝ} {f : Test m N}
      {c : Fin m → ℝ} {d : Fin N → ℝ},
      let B := (r - 1) * L
      Geometry r m N L K E h → Nested B L f → 1 ≤ D →
      (∑ x, c x) = 0 → (∑ y, d y) = 0 →
      (∑ x, (c x) ^ 2) + (∑ y, (d y) ^ 2) ≤ D ^ 2 →
      avg (fun w => |(cutoff B L K E f w : ℝ)| ^ 12) ≤ D ^ 12 →
      h ≤ δ → D ≤ δ * √(m : ℝ) → (L : ℝ) ≤ δ * m →
      avg (fun w => ((cutoff B L K E f w : ℝ) -
          score c d (inside K 0 w) (outside E 0 w)) ^ 2) ≤ δ * D ^ 2 →
      avg (fun w => min |(cutoff B L K E f w : ℝ) -
          partner r B L K E f (inside K (cutoff B L K E f w) w)
            (outside E (cutoff B L K E f w) w)| 1) ≤ δ →
      (∑ x, distSq (c x)) + (∑ y, distSq (d y)) ≤ ε * D ^ 2 := by
  obtain ⟨C, hC, maxes⟩ := lemma40 hr
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r1 : (1 : ℝ) ≤ r := by linarith
  obtain ⟨δ, θ, ρ, t, err, δ0, δ₈, θ0, ρ0, t0, err0, cond, budget⟩ := small_parameters r1 hε hC
  refine ⟨δ, δ0, ?_⟩
  intro m N L K E h D f c d B geom nest hD hc hd hq hm hh hDm hL hR hmatch
  let A : ℤ := K + L
  let U : ℤ := E + B
  let a : ℤ := K - B
  let u : ℤ := E - L
  let J : Finset ℤ := Icc (-(B : ℤ)) L
  let T := cutoff B L K E f
  let F := partner r B L K E f
  have hcq : (∑ x, (c x)^2) ≤ D^2 :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hq
  have hdq : (∑ y, (d y)^2) ≤ D^2 :=
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans hq
  have size := geom.room
  have m2 : 2 ≤ m := by
    have hp : 0 < r ^ 3 * L := by have := geom.L_pos; positivity
    rw [mul_assoc] at size
    omega
  have mR : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have nBase : (m : ℝ) / 2 ≤ N := by linarith [geom.outside_ge]
  have n2 : 1 < N := by
    have n : (1 : ℝ) < N := by linarith [geom.outside_ge]
    exact_mod_cast n
  have m0 : (0 : ℝ) < m := by positivity
  have n0 : (0 : ℝ) < N := by linarith
  have haTop : a ≤ A := by dsimp only [a,A]; omega
  have huTop : u ≤ U := by dsimp only [u,U]; omega
  have boxZero := geom.rectangle_sizes (a := a) (b := u) le_rfl
    (show a ≤ A from haTop) le_rfl (show u ≤ U from huTop)
  have boxTop := geom.rectangle_sizes (a := A) (b := U) (show a ≤ A from haTop)
    le_rfl (show u ≤ U from huTop) le_rfl
  have oneRow (z : ℕ) (z0 : (0 : ℝ) < z) (min mid top : ℤ)
      (hmin : (z : ℝ) ≤ 4 * r * (min : ℝ))
      (htop : (top : ℝ) ≤ 9 * z / 20) (hminTop : min ≤ top)
      (hmiddle : 0 ≤ mid) (hlowMid : min ≤ mid) (hmidTop : mid ≤ top)
      (nbase : (m : ℝ) / 2 ≤ z)
      (width : (top : ℝ) - min = r * L)
      (rat : |((r : ℝ) - 1) * ((mid : ℝ) / (z - (mid : ℝ))) - 1| ≤ 4 * r * h) :
      0 ≤ min ∧ 0 < top ∧ 2 * top < z ∧
      ((top : ℝ) - min) / z ≤ sizeConstant r * δ ∧
      |((r : ℝ) - 1) * (mid / (z - (top : ℝ))) - 1| ≤ sizeConstant r * δ := by
    have min0 : (0 : ℝ) < min := by
      by_contra! hn
      have hx := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (r : ℝ) by positivity) hn
      linarith
    have mn : (0 : ℤ) < min := by exact_mod_cast min0
    have hp : (2 : ℝ) * top < z := by linarith
    have sz : ((top : ℝ) - min) ≤ 2 * r * δ * z := by
      rw [width]
      have le := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ r by positivity)
      have le' := mul_le_mul_of_nonneg_left nbase (show 0 ≤ 2 * (r : ℝ) * δ by positivity)
      nlinarith
    refine ⟨mn.le, mn.trans_le hminTop, by exact_mod_cast hp, ?_, ?_⟩
    · refine ((div_le_iff₀ z0).2 sz).trans ?_
      unfold sizeConstant
      nlinarith [mul_nonneg δ0.le (mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (show 0 ≤ (r : ℝ) - 1 by linarith))]
    · have hm' : (mid : ℝ) ≤ top := by exact_mod_cast hmidTop
      have hmin' : (min : ℝ) ≤ mid := by exact_mod_cast hlowMid
      exact row_multiplier_small r1 z0 (by exact_mod_cast hmiddle) hm' (by linarith) hh
        ((sub_le_sub_left hmin' _).trans sz) rat
  have Br : (B : ℝ) + L = r * L := by
    dsimp [B]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring
  have wa : (A : ℝ) - a = r * L := by dsimp [a,A]; push_cast; linarith
  have wu : (U : ℝ) - u = r * L := by dsimp [u,U]; push_cast; linarith
  obtain ⟨a0, A0, A2, agap, acoef⟩ := oneRow m m0 a K A boxZero.1 boxTop.2.1 haTop
    geom.K_bounds.1.le (by dsimp [a]; omega) (by dsimp [A]; omega) (by linarith) wa geom.ratio_inside
  obtain ⟨u0, U0, U2, ugap, ucoef⟩ := oneRow N n0 u E U boxZero.2.2.1 boxTop.2.2.2 huTop
    geom.E_bounds.1.le (by dsimp [u]; omega) (by dsimp [U]; omega) nBase wu geom.ratio_outside
  have box (j : ℤ) (hj : j ∈ J) : a ≤ K + j ∧ K + j ≤ A ∧ u ≤ E - j ∧ E - j ≤ U := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.1 hj
    dsimp [a,A,u,U]
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨m1, m2'⟩ := maxes geom nest hD hm
  have hKsize : (A : ℝ) ≤ (9 / 20 : ℝ) * m := by linarith [boxTop.2.1]
  have hEsize : (U : ℝ) ≤ (9 / 20 : ℝ) * N := by linarith [boxTop.2.2.2]
  have htK : (K + (L : ℤ) : ℝ) ≤ (9 / 20 : ℝ) * m := by
    simpa only [A, Int.cast_add, Int.cast_natCast] using hKsize
  have htE : (E + (B : ℤ) : ℝ) ≤ (9 / 20 : ℝ) * N := by
    simpa only [U, Int.cast_add, Int.cast_natCast] using hEsize
  have htK' : (m : ℝ) ≤ 4 * r * (K + (L : ℤ) : ℝ) := by
    simpa only [A, Int.cast_add, Int.cast_natCast] using boxTop.1
  have htE' : (N : ℝ) ≤ 4 * r * (E + (B : ℤ) : ℝ) := by
    simpa only [U, Int.cast_add, Int.cast_natCast] using boxTop.2.2.1
  have aGap : ((K + (L : ℤ) : ℝ) - a) / m ≤ sizeConstant r * δ := by
    simpa only [A, Int.cast_add, Int.cast_natCast] using agap
  have uGap : ((E + (B : ℤ) : ℝ) - u) / N ≤ sizeConstant r * δ := by
    simpa only [U, Int.cast_add, Int.cast_natCast] using ugap
  have aCoef : |((r : ℝ) - 1) * (K / ((m : ℝ) - (K + (L : ℤ) : ℝ))) - 1| ≤ sizeConstant r * δ := by
    simpa only [A, Int.cast_add, Int.cast_natCast] using acoef
  have uCoef : |((r : ℝ) - 1) * (E / ((N : ℝ) - (E + (B : ℤ) : ℝ))) - 1| ≤ sizeConstant r * δ := by
    simpa only [U, Int.cast_add, Int.cast_natCast] using ucoef
  have left := oriented_integrality geom nest (MulEquiv.refl (Orders m N)) (show 1 < m by omega) (by linarith)
    hD hC δ0 δ₈ hDm θ0 ρ0 t0 err0 cond c d hc hd hcq A0 U2 htK htK'
    geom.K_bounds.1.le geom.E_bounds.1.le a0 u0 haTop huTop aGap aCoef
    (fun j => K + j) (fun j => E - j) box
    (fun j hj w => by
      change valueAt F (K + j) (E - j) w = _
      unfold valueAt F
      exact partner_eq_average r B L K E f _ _) hR hmatch m1 m2'
  let swap : Orders N m ≃* Orders m N := MulEquiv.prodComm
  have hb' (j : ℤ) (hj : j ∈ J) : u ≤ E - j ∧ E - j ≤ U ∧ a ≤ K + j ∧ K + j ≤ A :=
    ⟨(box j hj).2.2.1, (box j hj).2.2.2, (box j hj).1, (box j hj).2.1⟩
  have hR' : EE (fun w : Orders N m => ((T (swap w) : ℝ) -
      score d c (inside E 0 w) (outside K 0 w))^2) ≤ δ * D^2 := by
    have e := Fintype.expect_equiv swap.toEquiv
      (fun w : Orders N m => ((T (swap w) : ℝ) - score d c (inside E 0 w) (outside K 0 w))^2)
      (fun w : Orders m N => ((T w : ℝ) - score c d (inside K 0 w) (outside E 0 w))^2)
      (fun w => by simp [swap, score, inside, outside, add_comm])
    exact e.trans_le hR
  have right := oriented_integrality geom nest swap n2 nBase
    hD hC δ0 δ₈ hDm θ0 ρ0 t0 err0 cond d c hd hc hdq U0 A2 htE htE'
    geom.E_bounds.1.le geom.K_bounds.1.le u0 a0 huTop haTop uGap uCoef
    (fun j => E - j) (fun j => K + j) hb'
    (fun j hj w => by
      change partner r B L K E f (orderPrefix w.2 (K + j)) (orderPrefix w.1 (E - j)) = _
      rw [partner_eq_average]
      exact (expect_admissible_swap (orderPrefix w.2 (K + j)) (orderPrefix w.1 (E - j))
        (fun z => -((r : ℝ) - 1) * (T z : ℝ))).symm) hR' hmatch m1 m2'
  exact (add_le_add left right).trans (by
    have h := mul_le_mul_of_nonneg_right budget (sq_nonneg D)
    linarith)

end Exchange
