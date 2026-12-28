module

public import FixedProof.Exchange.History
public import FixedProof.Exchange.Window

@[expose] public section

/-! Lemma 45(1) on the nested-test chain. Its error depends on the
conditional exchange maxima of Lemma 40. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

theorem cutoff_chain_window {m N r L : ℕ} {K E : ℤ} {h : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (nest : Nested ((r - 1) * L) L f)
    (u : Orders m N) (F : Finset (Fin m) → Finset (Fin N) → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    let B := (r - 1) * L
    let T := cutoff B L K E f
    let σ := fun w => ((L : ℤ) - T w).toNat
    let ρ := fun w => ((L : ℤ) - T (u * w)).toNat
    let v := fun j w => F (inside K j w) (outside E j w)
    EE (fun w => if θ * (1 + (max (σ w) (ρ w) - min (σ w) (ρ w) : ℕ)) <
      |v (T (u * w)) w - v (T w) w| then (1 : ℝ) else 0) ≤
    16 / θ ^ 2 * (EE (fun w => (maxMoment B L K E 1 F w) ^ 2) +
      2 * √(EE (fun w => (maxMoment B L K E 2 F w) ^ 2))) := by
  let B := (r - 1) * L
  let n := B + L
  let rank := fun i : ℕ => (L : ℤ) - min i n
  let T := cutoff B L K E f
  let t := fun w => ((L : ℤ) - T w).toNat
  let t' := fun w => ((L : ℤ) - T (u * w)).toNat
  let A := history (m := m) (N := N) L K E
  let M := fun i (w : Orders m N) => F (inside K (rank i) w) (outside E (rank i) w)
  have hA := history_anti (m := m) (N := N) L K E
  have hM (i : ℕ) : Meas (A i) (M i) := by
    intro s hs w
    have hle : min i n ≤ i := min_le_left _ _
    have h := history_sees L K E (min i n) (anti_le hA hle hs) (1 : Orders m N) w
    simp only [one_mul] at h
    change F (inside K (rank i) (s • w)) (outside E (rank i) (s • w)) =
      F (inside K (rank i) w) (outside E (rank i) w)
    rw [h.1, h.2]
  have hs : Stop A t := by simpa only [one_mul] using both_cutoffs_stop geom 1 nest
  have ht : Stop A t' := both_cutoffs_stop geom u nest
  have tn (w : Orders m N) : t w ≤ n := by
    have h := (cutoff_bounds B L K E f w).1
    change -(B : ℤ) ≤ T w at h
    dsimp [t, n]
    omega
  have t'n (w : Orders m N) : t' w ≤ n := tn (u * w)
  have rankAt (w : Orders m N) : rank (t w) = T w := by
    dsimp [rank]
    rw [min_eq_left (tn w)]
    have h := (cutoff_bounds B L K E f w).2
    change T w ≤ L at h
    dsimp [t]
    omega
  have rankAt' (w : Orders m N) : rank (t' w) = T (u * w) := rankAt (u * w)
  have win := cutoff_window hA hM hs ht tn t'n hθ
  have value (w : Orders m N) : M (t w) w = F (inside K (T w) w) (outside E (T w) w) := by
    dsimp [M]
    rw [rankAt]
  have value' (w : Orders m N) : M (t' w) w =
      F (inside K (T (u * w)) w) (outside E (T (u * w)) w) := by
    dsimp [M]
    rw [rankAt']
  simp only [value, value'] at win
  have last (i : ℕ) (hi : n ≤ i) : M (i + 1) = M i := by
    simp only [M, rank, min_eq_right hi, min_eq_right (show n ≤ i + 1 by omega)]
  have step (w : Orders m N) (i p : ℕ) (hi : i < n) :
      ce (A i) (fun v => (M (i + 1) v - M i v) ^ p) w =
        moment K E ((L : ℤ) - i) p F w := by
    let j : ℤ := (L : ℤ) - i
    have hj : -(B : ℤ) < j := by dsimp [j, n] at *; omega
    have hL : j ≤ L := by dsimp [j]; omega
    obtain ⟨h1, h2, h3, h4⟩ := geom.valid (j := j) (by dsimp [B] at hj; omega) hL
    let a : Fin m := ⟨(K + j - 1).toNat, by omega⟩
    let b : Fin N := ⟨(E - j).toNat, by omega⟩
    have hstep := history_moment L K E i p w F a b (by dsimp [a]; omega) (by dsimp [b]; omega)
    have r1 : rank i = j := by dsimp only [rank, j]; rw [min_eq_left (Nat.le_of_lt hi)]
    have r2 : rank (i + 1) = j - 1 := by
      dsimp only [rank, j]
      rw [min_eq_left (show i + 1 ≤ n by omega)]
      push_cast
      ring
    simpa only [M, r1, r2, A, moment, j] using hstep
  have member_max (w : Orders m N) (i p : ℕ) (hi : i < n) :
      |moment K E ((L : ℤ) - i) p F w| ≤ maxMoment B L K E p F w := by
    have hj : ((L : ℤ) - i) ∈ Ioc (-(B : ℤ)) L := by
      rw [mem_Ioc]
      dsimp [n] at hi
      exact ⟨by omega, by omega⟩
    unfold maxMoment
    apply le_sup' (id : ℝ → ℝ)
    exact mem_insert_of_mem (mem_image.2 ⟨_, hj, rfl⟩)
  have zero_max (w : Orders m N) (p : ℕ) : 0 ≤ maxMoment B L K E p F w :=
    le_sup' id (mem_insert_self _ _)
  have max1 (w : Orders m N) (i : ℕ) : |dr A M i w| ≤ maxMoment B L K E 1 F w := by
    by_cases hi : i < n
    · have e : dr A M i w = moment K E ((L : ℤ) - i) 1 F w := by
        unfold dr
        rw [← congrFun (ce_of_meas (hM i)) w,
          ← congrFun (ce_sub (H := A i) (M (i + 1)) (M i)) w]
        simpa only [pow_one] using step w i 1 hi
      rw [e]
      exact member_max w i 1 hi
    · rw [dr, last i (le_of_not_gt hi), ce_of_meas (hM i), sub_self, abs_zero]
      exact zero_max w 1
  have max2 (w : Orders m N) (i : ℕ) : rawSecond A M i w ≤ maxMoment B L K E 2 F w := by
    by_cases hi : i < n
    · have e : rawSecond A M i w = moment K E ((L : ℤ) - i) 2 F w := step w i 2 hi
      rw [e]
      exact (le_abs_self _).trans (member_max w i 2 hi)
    · have z : rawSecond A M i w = 0 := by
        unfold rawSecond ce
        simp [last i (le_of_not_gt hi)]
      rw [z]
      exact zero_max w 2
  have bound {g : ℕ → ℝ} {c : ℝ} (hc : ∀ i, g i ≤ c) (k : ℕ) : rmax g k ≤ c := by
    induction k with
    | zero => exact hc 0
    | succ k ih =>
      rw [rmax_succ]
      exact max_le ih (hc (k + 1))
  have raw0 (w : Orders m N) (i : ℕ) : 0 ≤ rawSecond A M i w :=
    expect_nonneg fun _ _ => sq_nonneg _
  have one := EE_mono fun w => pow_le_pow_left₀
    (rmax_nonneg (fun _ => abs_nonneg _) n) (bound (max1 w) n) 2
  have two := EE_mono fun w => pow_le_pow_left₀
    (rmax_nonneg (raw0 w) n) (bound (max2 w) n) 2
  exact win.trans (mul_le_mul_of_nonneg_left
    (add_le_add one (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt two) (by norm_num)))
    (by positivity))

end Exchange
