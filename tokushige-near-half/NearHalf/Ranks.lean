module

public import NearHalf.Concentration

@[expose] public section

/-! Strict middle ranks and the finite star versus one-omission tie. -/
open EF Finset
namespace NearHalf
variable {n j r N x : ℕ}

def mid (n : ℕ) := (n+1)/2
def second (n : ℕ) := n.choose (mid n-1)

theorem mid_bounds (hn : 2 ≤ n) : 1 ≤ mid n ∧ mid n ≤ n := by unfold mid; omega

theorem mid_choose (n : ℕ) : n.choose (mid n) = central n :=
  Nat.choose_symm_of_eq_add (by unfold mid; omega : n = mid n + n/2)

theorem below_middle {i j n : ℕ} (h : i < j) (le : j ≤ n/2) :
    n.choose i < n.choose j := by
  induction j,h using Nat.le_induction with
  | base =>
    have h := Nat.choose_succ_right_eq n i
    have pos := Nat.choose_pos (by omega : i ≤ n)
    have e : n.choose i * (i+1) < n.choose (i+1)*(i+1) := by
      rw [h]; exact Nat.mul_lt_mul_of_pos_left (by omega) pos
    exact Nat.lt_of_mul_lt_mul_right e
  | succ j h ih => exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem middle_eq {j n : ℕ} (hj : j ≤ n) (h : n.choose j = central n) :
    j = n/2 ∨ j = mid n := by
  by_contra! bad
  unfold mid at bad
  unfold central at h
  rcases lt_or_ge j (n/2) with lt|le
  · exact (below_middle lt le_rfl).ne h
  rw [← Nat.choose_symm hj] at h
  exact (below_middle (by omega : n-j < n/2) le_rfl).ne h

theorem second_pos (hn : 2 ≤ n) : 0 < second n :=
  Nat.choose_pos (by unfold mid; omega)

theorem second_le (n : ℕ) : second n ≤ central n := Nat.choose_le_middle _ _

theorem second_bound (hj : j < mid n) : n.choose j ≤ second n ∧
    (n.choose j = second n → j = mid n-1) := by
  by_cases h : j = mid n-1
  · subst j; exact ⟨le_rfl,fun _ => rfl⟩
  have lt : n.choose j < second n := below_middle (by omega) (by unfold mid; omega)
  exact ⟨lt.le,fun he => (lt.ne he).elim⟩

theorem above_second (hj : mid n < j) (le : j ≤ n) : n.choose j ≤ second n := by
  rw [← Nat.choose_symm le]
  exact (second_bound (by unfold mid at *; omega)).1

theorem pair_optimal (hn : 2 ≤ n) (hx : 2 ≤ x) {i j : ℕ}
    (lt : i < j) (le : j ≤ n) :
    x*n.choose j+n.choose i ≤ x*central n+second n ∧
    (x*central n+second n ≤ x*n.choose j+n.choose i → j = mid n ∧ i = mid n-1) := by
  have p := central_pos n
  by_cases hi : i < mid n
  · have h := second_bound hi
    have b : n.choose j ≤ central n := Nat.choose_le_middle _ _
    have m := Nat.mul_le_mul_left x b
    refine ⟨by omega,fun eq => ?_⟩
    have ej : n.choose j = central n := by
      by_contra! no
      have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne b no) (by omega : 0 < x)
      omega
    have ei := h.2 (by omega)
    rcases middle_eq le ej with he|he <;> unfold mid at * <;> omega
  have b := above_second (by omega : mid n < j) le
  have u : n.choose i ≤ central n := Nat.choose_le_middle _ _
  have v := second_le n
  have mx := Nat.mul_le_mul_left x b
  by_cases e : second n = central n
  · have hj : n.choose j < central n := by
      apply lt_of_le_of_ne (b.trans v)
      intro eq
      have := middle_eq le eq
      unfold mid at *; omega
    have := Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < x)
    omega
  have gap : x*second n+central n < x*central n+second n := by
    have lt := lt_of_le_of_ne v e
    nlinarith [Nat.mul_lt_mul_of_pos_left lt (show 0 < x-1 by omega), Nat.sub_mul x 1 (second n), Nat.sub_mul x 1 (central n)]
  omega

theorem even_step (hn : 2 ≤ n) (h : mid n = n/2) :
    central (n+1) = central n + second n ∧ second n < central n := by
  unfold central second
  have e : (n+1)/2 = n/2 := h
  rw [e,h,Nat.choose_succ_left n _ (by omega)]
  exact ⟨by omega,below_middle (by omega) le_rfl⟩

theorem odd_step (h : mid n ≠ n/2) :
    central (n+1) = 2*central n ∧ second n = central n := by
  have eq : mid n = n/2+1 := by unfold mid at h ⊢; omega
  have e := mid_choose n
  rw [eq] at e
  unfold central at *
  unfold second
  rw [show (n+1)/2 = n/2+1 from eq,Nat.choose_succ_succ',e]
  simp [mid,show (n+1)/2 = n/2+1 from eq,two_mul]

theorem central_growth (hn : 2 ≤ n) (r : ℕ) : central (n+r) ≤ 2^r*central n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    by_cases h : mid (n+r) = (n+r)/2
    · have := even_step (by omega : 2 ≤ n+r) h
      omega
    rw [(odd_step h).1]; omega

theorem finite_tie (hn : 2 ≤ n) (hr : 3 ≤ r) (hx : x+1 = 2^r) :
    central (n+r) < x*central n + second n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
  rw [pow_add] at hx
  have pow : 0 < (2:ℕ)^s := by positivity
  have eq : x*central n + central n = 4*2^s*central n := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,hx]; rfl
  rw [← Nat.add_assoc]
  apply lt_of_le_of_lt (central_growth (by omega : 2 ≤ n+2) s)
  by_cases h : mid n = n/2
  · obtain ⟨a,b⟩ := even_step hn h
    have c := central_growth (by omega : 2 ≤ n+1) 1
    change central (n+2) ≤ 2*central (n+1) at c
    have le : central (n+2) ≤ 2*(central n + second n) := by omega
    have g := Nat.mul_le_mul_left (2^s) le
    nlinarith [Nat.mul_le_mul_left (2^s) b.le]
  · obtain ⟨a,b⟩ := odd_step h
    have he : mid (n+1) = (n+1)/2 := by unfold mid at *; omega
    have c := even_step (by omega : 2 ≤ n+1) he
    change central (n+2) = central (n+1) + second (n+1) ∧ second (n+1) < central (n+1) at c
    have le : central (n+2) < 4*central n := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left le pow]
end NearHalf
