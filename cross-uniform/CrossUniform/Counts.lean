module

public import CrossUniform.Boundary
public import CrossUniform.Sums
public import CrossUniform.Rate

@[expose] public section

open Finset
namespace CrossUniform
open Numeric
open Orders (ask)

variable {s r t u M N : ℕ}

theorem cumulative_step (i : ℤ) :
    cumulative M N s r i - cumulative M N s r (i-1) =
      if i ∈ support M N s r then mass M N s r i else 0 := by
  classical
  unfold cumulative
  rw [← sum_sub_distrib]
  have eq (j : ℤ) : (if j ≤ i then (1:ℚ) else 0)*mass M N s r j -
      (if j ≤ i-1 then (1:ℚ) else 0)*mass M N s r j =
      if i = j then mass M N s r j else 0 := by
    split <;> split <;> split <;> first | omega | ring
  simp_rw [eq]
  simp

theorem cumulative_vanish (M N s r : ℕ) :
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (cumulative M N s r (-j) : ℝ) = 0 := by
  refine ⟨s+1,fun j hj => ?_⟩
  have he : cumulative M N s r (-j) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := (mem_support.mp hi).lo
    rw [ite_eq_right (by omega : ¬i ≤ -(j:ℤ)),zero_mul]
  rw [he,Rat.cast_zero]

theorem step_low (s r K L j : ℕ) :
    let H := cumulative (s+K) (r+L) s r
    (H (-j) : ℝ) - (H (-(↑(j+1:ℕ))) : ℝ) = low s K j * low r L j := by
  intro H
  rw [← Rat.cast_sub,show -(↑(j+1:ℕ):ℤ) = -(j:ℤ)-1 by omega]
  unfold H
  rw [cumulative_step]
  by_cases he : -(j:ℤ) ∈ support (s+K) (r+L) s r
  · have h1 := (mem_support.mp he).lo
    have h2 := (mem_support.mp he).lo'
    rw [ite_eq_left he,mass,low,low,ite_eq_left (by omega : j ≤ s),ite_eq_left (by omega : j ≤ r),
      show ask s (-j) = s-j by unfold ask;omega,show ask r (-j) = r-j by unfold ask;omega]
    push_cast; rfl
  · rw [ite_eq_right he,Rat.cast_zero,low,low]
    split <;> split <;> simp
    exfalso
    apply he
    rw [mem_support]
    constructor <;> try unfold ask
    all_goals omega

theorem step_high (s r K L j : ℕ) :
    let H := cumulative (s+K) (r+L) s r
    (H (j+1):ℝ) - (H j:ℝ) = high s K j * high r L j := by
  intro H
  have he := cumulative_step (M := s+K) (N := r+L) (s := s) (r := r) (j+1)
  rw [add_sub_cancel_right] at he
  rw [← Rat.cast_sub,he,high,high]
  split
  · rw [mass,show ask s (j+1) = s+j+1 by unfold ask;omega,
      show ask r (j+1) = r+j+1 by unfold ask;omega]
    push_cast; rfl
  rename_i hn
  by_cases h1 : s+K < s+j+1
  · simp [Nat.choose_eq_zero_of_lt h1]
  by_cases h2 : r+L < r+j+1
  · simp [Nat.choose_eq_zero_of_lt h2]
  exfalso
  apply hn
  rw [mem_support]
  constructor <;> try unfold ask
  all_goals omega

theorem cast_central (s r K L : ℕ) :
    (mass (s+K) (r+L) s r 0 : ℝ) = central s r K L := by
  simp [mass,central,low,ask]

theorem rate_inverse (s r t u : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (rate t u s r : ℝ) * invRate s r (t+s) (u+r) = 1 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  unfold rate invRate x
  push_cast
  field_simp

end CrossUniform
