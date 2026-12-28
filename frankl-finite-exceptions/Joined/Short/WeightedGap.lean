module

public import Joined.Short.Weighted

@[expose] public section

/-! The weighted second moment of the gap on the good event. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a} {q : PrecisionScore a.n} {D : Family a.n}
  {M L : ℕ} {Ω C c E : ℝ}

theorem expectation_mono {Ω' : Type*} (S : Finset Ω') {f g : Ω' → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    expectation S f ≤ expectation S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem expectation_add {Ω' : Type*} (S : Finset Ω') (f g : Ω' → ℝ) :
    expectation S (fun x => f x + g x) = expectation S f + expectation S g := by
  unfold expectation; rw [sum_add_distrib, add_div]

theorem expectation_const_mul {Ω' : Type*} (S : Finset Ω') (k : ℝ) (f : Ω' → ℝ) :
    expectation S (fun x => k * f x) = k * expectation S f := by
  unfold expectation; rw [← mul_sum, mul_div_assoc]

theorem expectation_sum {Ω' ι : Type*} (S : Finset Ω') (J : Finset ι) (f : ι → Ω' → ℝ) :
    expectation S (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, expectation S (f j) := by
  unfold expectation; rw [sum_comm, sum_div]

theorem expectation_const {Ω' : Type*} {S : Finset Ω'} (hS : S.Nonempty) (k : ℝ) :
    expectation S (fun _ => k) = k := by
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold expectation; rw [sum_const, nsmul_eq_mul]; field_simp

/-- Range of ranks met when the central score is about `n P`. -/
noncomputable def shell (b : Split a) (n : ℕ) : ℕ := ⌈b.P * (n + 3)⌉₊

theorem geometric_shells (N : ℕ) {A : ℝ} (hA : 6 ≤ A) :
    ∑ n ∈ range N, Real.exp (-(A * n)) * ((n : ℝ) + 4) ≤ 8 := by
  have h (n : ℕ) : Real.exp (-(A * n)) * ((n : ℝ) + 4) ≤ 4 * (1/2 : ℝ)^n := by
    have h₁ : Real.exp (-(A * n)) ≤ (1/4 : ℝ)^n := by
      have h₂ : Real.exp (-A) ≤ 1/4 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have := Real.add_one_le_exp A
        linarith
      calc
        _ = Real.exp (-A) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ n
    have h₃ : (n : ℝ) + 4 ≤ 4 * 2^n := by
      have : (n : ℝ) + 1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    calc
      _ ≤ (1/4 : ℝ)^n * (4 * 2^n) := mul_le_mul h₁ h₃ (by positivity) (by positivity)
      _ = 4 * ((1/4 : ℝ) * 2)^n := by rw [mul_pow]; ring
      _ = _ := by norm_num
  calc
    _ ≤ ∑ n ∈ range N, 4 * (1/2 : ℝ)^n := sum_le_sum fun n _ => h n
    _ = 4 * ∑ n ∈ range N, (1/2 : ℝ)^n := by rw [mul_sum]
    _ ≤ 4 * 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have := geom_sum_eq (show (1/2 : ℝ) ≠ 1 by norm_num) N
      rw [this]
      have : (0 : ℝ) ≤ (1/2)^N := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    _ = 8 := by norm_num

open Classical in
/-- **Lemma 30.1(c), good event.** -/
theorem weighted_gap (h : RecoveryFacts b q D M L Ω C c E) {A hi lo : ℝ} (hA : 6 ≤ A)
    (hh : 0 ≤ hi) (hh' : hi ≤ b.P / 20) (hl : 0 ≤ lo) (hl' : lo ≤ hi) :
    expectation (univ : Finset (ChainOrders b)) (fun o => if Good b q M L o then
      centralWeight b q A o * (cutoffGap q D hi lo M L o)^2 else 0) ≤
      (40000000 * C^2 + 32 * (Real.exp 3 / c * E)) * (b.P * q.budget b) := by
  have hP := h.P_pos
  have hP₁ : 1 ≤ b.P := by linarith [h.P_large]
  have hC := h.one_le
  let N := ⌊(L : ℝ) / (4 * b.P)⌋₊ + 1
  let F (n : ℕ) (o : ChainOrders b) := (chainDev h.hm q (shell b n) o + 1)^2
  have hshell (n : ℕ) (hn : (n : ℝ) ≤ (L : ℝ) / (4 * b.P)) : (shell b n : ℝ) ≤ Ω := by
    have h₁ : (shell b n : ℝ) ≤ b.P * (n + 3) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h₂ : b.P * n ≤ L / 4 := by
      have := mul_le_mul_of_nonneg_left hn hP.le
      refine this.trans (le_of_eq (by field_simp))
    have h₃ := h.wide
    have h₄ : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hpt (o : ChainOrders b) : (if Good b q M L o then
      centralWeight b q A o * (cutoffGap q D hi lo M L o)^2 else 0) ≤
      100 * ∑ n ∈ range N, Real.exp (-(A * n)) * F n o +
      32 * (if Good b q M L o then centralWeight b q A o * (b.P *
        ∑ j ∈ paidRanks q D hi lo M L o, discrepancy b q D 1 ((chainOfOrders o).row j)) else 0) := by
    split_ifs with ho
    · obtain ⟨hz₁, hz₂, hG⟩ := h.gap_le (hi := hi) (lo := lo) hh hh' hl hl' ho
      let x := |centralScore q o| / b.P
      let n := ⌊x⌋₊
      have hx : 0 ≤ x := by positivity
      have hn₁ : (n : ℝ) ≤ x := Nat.floor_le hx
      have hn₂ : x < n + 1 := Nat.lt_floor_add_one x
      have hxL : x ≤ (L : ℝ) / (4 * b.P) := by
        have h1 := div_le_div_of_nonneg_right ho.2 hP.le
        rwa [div_div] at h1
      have hnN : n ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor hxL))
      have hWΩ := hshell n (hn₁.trans hxL)
      obtain ⟨r₁, r₂, r₃, r₄⟩ := h.room _ hWΩ
      have hint := abs_le.mp h.score.intercept
      have hlarge := h.large
      have hZ : |centralScore q o| ≤ b.P * (n + 1) := by
        have := (div_lt_iff₀ hP).mp hn₂
        linarith
      have hZ' := abs_le.mp hZ
      have hR := cutoff_payment (hi := hi) (lo := lo) h.hm h.shifted h.score.step h.feasible_clip
        hP hh hl (chainDev_nonneg h.hm q (shell b n) o) o (fun j hj => by
          obtain ⟨_, hjG⟩ := mem_filter.mp hj
          have h₁ := abs_le.mp (hjG.trans hG)
          unfold centre at h₁
          have hs : b.P * (n + 3) ≤ shell b n := Nat.le_ceil _
          refine score_change_le_chainDev h.hm q (by omega) (by omega) o ?_ ?_
          · have : -(shell b n : ℝ) ≤ j := by linarith [h₁.1, hint.1, hZ'.1]
            exact_mod_cast this
          · have : (j : ℝ) ≤ shell b n := by linarith [h₁.2, hint.2, hZ'.2]
            exact_mod_cast this) hz₁ hz₂ (by linarith)
      have hw₀ : 0 ≤ centralWeight b q A o := (Real.exp_pos _).le
      have hw : centralWeight b q A o ≤ Real.exp (-(A * n)) := by
        rw [centralWeight_eq]
        refine Real.exp_le_exp.mpr ?_
        have e : |centralScore q o / b.P| = x := by
          rw [abs_div, abs_of_pos hP]
        rw [e]
        have h₁ : 0 ≤ b.cStar * (centralScore q o / b.P)^2 / 2 := by
          have := h.star.1
          positivity
        have h₂ := mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ A by linarith)
        linarith
      have h₁ := mul_le_mul_of_nonneg_left hR hw₀
      have hF : 0 ≤ F n o := sq_nonneg _
      have h₂ : centralWeight b q A o * F n o ≤ ∑ n ∈ range N, Real.exp (-(A * n)) * F n o :=
        (mul_le_mul_of_nonneg_right hw hF).trans (single_le_sum
          (f := fun n : ℕ => Real.exp (-(A * n)) * F n o)
          (fun n _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hnN)
      change _ ≤ _ * (100 * F n o + _) at h₁
      nlinarith
    · have : 0 ≤ ∑ n ∈ range N, Real.exp (-(A * n)) * F n o :=
        sum_nonneg fun n _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith
  have hF (n : ℕ) (hn : n ∈ range N) : expectation (univ : Finset (ChainOrders b)) (F n) ≤
      40002 * C^2 * b.P * (n + 4) := by
    have hnL : (n : ℝ) ≤ (L : ℝ) / (4 * b.P) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hn))).trans (Nat.floor_le (by positivity))
    obtain ⟨r₁, r₂, r₃, r₄⟩ := h.room _ (hshell n hnL)
    have h₁ := chainDev_second_moment h.hm h.score r₁ r₂ r₃ r₄
    have h₂ : expectation (univ : Finset (ChainOrders b)) (F n) ≤
        expectation univ (fun o => 2 * (chainDev h.hm q (shell b n) o)^2 + 2) :=
      expectation_mono _ fun o _ => by
        dsimp only [F]
        nlinarith [sq_nonneg (chainDev h.hm q (shell b n) o - 1)]
    rw [expectation_add, expectation_const_mul, expectation_const univ_nonempty] at h₂
    have h₃ : (shell b n : ℝ) ≤ b.P * (n + 3) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h₄ : (shell b n : ℝ) ≤ b.P * (n + 4) := by linarith
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 20000 * C^2 by positivity)
    have h₆ : 1 ≤ C^2 * (b.P * (n + 4)) := by
      have e1 : 1 ≤ C^2 := one_le_pow₀ hC
      have e2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e3 : 1 ≤ b.P * (n + 4) := by nlinarith
      nlinarith
    linarith
  refine (expectation_mono _ fun o _ => hpt o).trans ?_
  rw [expectation_add, expectation_const_mul, expectation_const_mul, expectation_sum]
  have h₁ : ∑ n ∈ range N, expectation (univ : Finset (ChainOrders b))
      (fun o => Real.exp (-(A * n)) * F n o) ≤ 40002 * C^2 * b.P * 8 := by
    calc
      _ ≤ ∑ n ∈ range N, (40002 * C^2 * b.P) * (Real.exp (-(A * n)) * ((n : ℝ) + 4)) := by
        refine sum_le_sum fun n hn => ?_
        rw [expectation_const_mul]
        refine (mul_le_mul_of_nonneg_left (hF n hn) (Real.exp_pos _).le).trans (le_of_eq (by ring))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_shells N hA) (by positivity)
  have h₂ := weighted_discrepancy h hA hh hh' hl hl'
  have h₃ : C^2 * b.P ≤ C^2 * (b.P * q.budget b) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact le_mul_of_one_le_right hP.le h.budget
  have h₄ : 0 ≤ C^2 * (b.P * q.budget b) := le_trans (by positivity) h₃
  nlinarith

end WindowShort
