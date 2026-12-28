module

public import FixedProof.FixedWindowVariance
public import FixedProof.MovingWindowWeight
public import FixedProof.Last.Weight

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1200000 in
/-- The square of the local score variation on the moving R62 window
has weighted mean at most a constant times the variance scale. -/
theorem cutoff_moving_window {r n m t u d K L : ℕ} {h η C : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r)) (C1 : 1 ≤ C)
    {c : Fin n → ℝ} (cent : Centred m c) :
    let B := (r - 1) * L
    let P := √(m : ℝ)
    let Z := fun σ => lin c (chain m d σ K)
    let y := fun σ => Z σ / P
    ∃ U : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ U σ) ∧
      (∀ σ ∈ sides n m, ∀ j ∈ Ioc (-(B : ℤ)) (L : ℤ),
        |(j : ℝ) - Z σ| ≤ P → |lin c (chain m d σ (rank K j)) - Z σ| ≤ U σ) ∧
      avg n m (fun σ => Curved.weight (lam r n m) (y σ) * Real.exp (-C * |y σ|) * U σ ^ 2) ≤
        4096 * normSq c / P := by
  intro B P Z y
  let W (i : ℕ) := min B ⌈((i : ℝ) + 2) * P⌉₊
  have P0 : 0 < P := cut.P0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := cut.m0; omega)
  have P1 : 1 ≤ P := by
    change 1 ≤ √(m : ℝ)
    simpa using Real.sqrt_le_sqrt m1
  have hN : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have a := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [a, cut.hN]
  have n0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast cut.N0
  have hk : (r + 2) * (B + r) ≤ K := frame.hK
  have he : (r + 2) * (B + r) + (u + t - 1) + K ≤ d := frame.he
  have two : 2 * B + 1 ≤ K ∧ 2 * B + 1 + K ≤ d := by
    have a := Nat.mul_le_mul_right (B + r) (show 2 ≤ r + 2 by omega)
    have := cut.hr
    omega
  have ik : K + B < m := by
    have a := Nat.mul_le_mul_right K (show 2 ≤ r by have := cut.hr; omega)
    have hm := frame.hm
    omega
  have ok : d - K + B < n - m := by have := cut.hdm; omega
  have mag : (8 : ℝ) * B ≤ m := by
    have h := fit.trans (div_le_div_of_nonneg_left cut.m0'.le (by norm_num : (0 : ℝ) < 8)
      (by linarith only [cut.r3] : (8 : ℝ) ≤ 64 * r))
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp h |> fun e => by linarith only [e]
  have every (i : ℕ) :
      ∃ V : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ V σ) ∧
        (∀ σ ∈ sides n m, ∀ j : ℤ, |j| ≤ (W i : ℤ) →
          |lin c (chain m d σ (rank K j)) - Z σ| ≤ V σ) ∧
        avg n m (fun σ => V σ ^ 2) ≤ (512 * normSq c / P) * ((i : ℝ) + 3) := by
    have jb : W i ≤ B := min_le_left _ _
    have hs : 8 * B ≤ m := by exact_mod_cast mag
    have ho : 4 * B ≤ n - m := by exact_mod_cast (show 4 * (B : ℝ) ≤ (n - m : ℕ) by linarith only [mag, hN])
    have B1 : 2 ≤ B := by
      have hr := cut.hr
      have hL := frame.hL
      have a := Nat.mul_le_mul_left (r - 1) hL
      omega
    obtain ⟨V, hV, pt, est⟩ := chain_window_variance cut.mn cut.hKd
      (jb.trans (by omega)) (jb.trans (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) cent
    refine ⟨V, hV, pt, est.trans ?_⟩
    have total : (∑ x ∈ IU n m, c x ^ 2) + (∑ x ∈ OV n m, c x ^ 2) = normSq c :=
      sum_add_sum_compl _ _
    have wi : (W i : ℝ) ≤ ((i : ℝ) + 3) * P := by
      have qb : (W i : ℝ) ≤ (⌈((i : ℝ) + 2) * P⌉₊ : ℕ) := Nat.cast_le.mpr (show W i ≤ ⌈((i : ℝ) + 2) * P⌉₊ from min_le_right _ _)
      have cw := Nat.ceil_lt_add_one (show 0 ≤ ((i : ℝ) + 2) * P by positivity)
      nlinarith only [qb, cw, P1]
    have wI : (W i : ℝ) / (m : ℝ) ≤ ((i : ℝ) + 3) / P := by
      rw [div_le_div_iff₀ cut.m0' P0, ← show P ^ 2 = (m : ℝ) by exact Real.sq_sqrt cut.m0'.le]
      nlinarith only [mul_le_mul_of_nonneg_right wi P0.le]
    have wO : (W i : ℝ) / (n - m : ℕ) ≤ 2 * ((i : ℝ) + 3) / P := by
      calc
        _ ≤ 2 * (W i : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ n0 cut.m0']
          nlinarith only [mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ W i by positivity)]
        _ ≤ _ := by rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left wI (by norm_num)
    have wI' : (W i : ℝ) / (m : ℝ) ≤ 2 * ((i : ℝ) + 3) / P :=
      wI.trans (by rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
    have x := mul_le_mul_of_nonneg_right wI' (sum_nonneg fun _ _ => sq_nonneg _ :
      0 ≤ ∑ x ∈ IU n m, c x ^ 2)
    have z := mul_le_mul_of_nonneg_right wO (sum_nonneg fun _ _ => sq_nonneg _ :
      0 ≤ ∑ x ∈ OV n m, c x ^ 2)
    calc
      _ ≤ 256 * ((2 * ((i : ℝ) + 3) / P) * (∑ x ∈ IU n m, c x ^ 2) +
          (2 * ((i : ℝ) + 3) / P) * (∑ x ∈ OV n m, c x ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add x z) (by norm_num)
      _ = _ := by rw [← mul_add, total]; ring
  choose V hV pt est using every
  let U := fun σ => V ⌊|y σ|⌋₊ σ
  refine ⟨U, fun _ => hV _ _, ?_, ?_⟩
  · intro σ hσ j hj near
    apply pt _ σ hσ j
    have ⟨lo, hi⟩ := mem_Ioc.mp hj
    have bj : |j| ≤ (B : ℤ) := abs_le.mpr ⟨lo.le, hi.trans (by
      have h := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by have := cut.hr; omega)
      exact_mod_cast (show L ≤ B by simpa [B] using h))⟩
    have zy : |Z σ| = |y σ| * P := by
      dsimp [y]
      rw [abs_div, abs_of_pos P0, div_mul_cancel₀ _ P0.ne']
    have b : |(j : ℝ)| ≤ ((⌊|y σ|⌋₊ : ℝ) + 2) * P := by
      have triangle := abs_add_le ((j : ℝ) - Z σ) (Z σ)
      rw [sub_add_cancel, zy] at triangle
      have f := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one |y σ|).le P0.le
      nlinarith only [triangle, near, f]
    have bc : |j| ≤ (⌈((⌊|y σ|⌋₊ : ℝ) + 2) * P⌉₊ : ℕ) := by
      exact_mod_cast b.trans (Nat.le_ceil _)
    simpa only [W, Nat.cast_min] using le_min bj bc
  · let M := 1 + ∑ σ : Equiv.Perm (Fin n), ⌊|y σ|⌋₊
    have crop (σ : Equiv.Perm (Fin n)) (_ : σ ∈ sides n m) : ⌊|y σ|⌋₊ < M :=
      by
        have h := single_le_sum (s := univ) (f := fun σ => ⌊|y σ|⌋₊) (fun _ _ => Nat.zero_le _) (mem_univ σ)
        simpa [M, Nat.add_comm] using Nat.lt_succ_of_le h
    have E0 : 0 ≤ 512 * normSq c / P := by unfold normSq; positivity
    have b := Curved.moving_window_weighted_sq y U V cut.lam_pos.le C1 E0 M crop (fun _ _ => le_rfl)
      (fun i _ => est i)
    exact b.trans_eq (by ring)

end Last
