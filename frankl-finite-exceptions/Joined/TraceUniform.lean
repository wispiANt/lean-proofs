module

public import Mathlib.Data.Nat.Choose.Basic
public import Joined.PoolTraceMarginals

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def membershipCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

theorem membershipCount_le {n : ℕ} (x : Fin n → Bool) : membershipCount x ≤ n := by
  unfold membershipCount
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℕ) := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = n := by simp

@[simp] theorem membershipCount_snoc {n : ℕ} (g : Fin n → Bool) (b : Bool) :
    membershipCount (Fin.snoc g b) = membershipCount g + if b then 1 else 0 := by
  unfold membershipCount
  rw [Fin.sum_univ_castSucc]
  simp

theorem choose_probability_true {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (_ham : a ≤ m) :
    (m.choose a : ℝ) * ((a : ℝ) / m) = ((m-1).choose (a-1) : ℝ) := by
  have h₁ := Nat.add_one_mul_choose_eq (m-1) (a-1)
  rw [show m-1+1 = m by omega, show a-1+1 = a by omega] at h₁
  have h₂ : (m : ℝ) * ((m-1).choose (a-1) : ℝ) = (m.choose a : ℝ) * a := by exact_mod_cast h₁
  field_simp
  linarith

theorem choose_probability_false {m a : ℕ} (hm : 0 < m) (ham : a ≤ m) :
    (m.choose a : ℝ) * (1-(a : ℝ) / m) = ((m-1).choose a : ℝ) := by
  have h := Nat.choose_succ_right_eq (m-1) a
  have he : (m-1)+1 = m := by omega
  have h₁ : (m.choose a : ℝ) * ((m : ℝ) - a) = ((m-1).choose a : ℝ) * m := by
    calc
      (m.choose a : ℝ) * ((m : ℝ) - a) =
          (m.choose a : ℝ) * ((m-a : ℕ) : ℝ) := by rw [Nat.cast_sub ham]
      _ = _ := by
        have hh := Nat.choose_mul_succ_eq (m-1) a
        simpa only [he, Nat.cast_mul, mul_comm] using congrArg (fun x : ℕ => (x : ℝ)) hh.symm
  field_simp
  nlinarith only [h₁]

/-- A sequential sample with inclusion chance equal to remaining quota
divided by remaining slots is uniform on the fixed-rank membership slice. -/
theorem uniform_trace_mass (M k : ℕ) (hk : k ≤ M) :
    ∀ n ≤ M, ∀ h : Fin n → Bool,
    finiteTraceMass (fun i g => bitTransition (((k-membershipCount g : ℕ) : ℝ) / (M-i : ℕ))) n h =
      if membershipCount h ≤ k then
        (((M-n).choose (k-membershipCount h) : ℝ) / M.choose k) else 0 := by
  intro n
  induction n with
  | zero =>
    intro _ h
    simp [finiteTraceMass, membershipCount, (Nat.choose_pos hk).ne']
  | succ n ih =>
    intro hn h
    let g := Fin.init h
    let b := h (Fin.last n)
    let m := M-n
    let a := k-membershipCount g
    have hm : 0 < m := by dsimp [m]; omega
    have he : Fin.snoc g b = h := Fin.snoc_init_self h
    rw [← he, finiteTraceMass_snoc, ih (by omega), membershipCount_snoc]
    change (if membershipCount g ≤ k then (m.choose a : ℝ) / M.choose k else 0) *
        bitTransition ((a : ℝ) / m) b =
      if membershipCount g + (if b then 1 else 0) ≤ k then
        (((m-1).choose (k-(membershipCount g + if b then 1 else 0)) : ℝ) / M.choose k)
      else 0
    by_cases hcap : membershipCount g ≤ k
    · rw [ite_eq_left hcap]
      by_cases ha : a ≤ m
      · cases hb : b
        · simp only [bitTransition, Bool.false_eq_true, ite_false, Nat.add_zero, hcap, ite_true]
          rw [div_mul_eq_mul_div, choose_probability_false hm ha]
        · by_cases ha₀ : 0 < a
          · have hcap' : membershipCount g+1 ≤ k := by dsimp [a] at ha₀; omega
            simp only [bitTransition, ite_true, hcap']
            rw [div_mul_eq_mul_div, choose_probability_true hm ha₀ ha]
            congr 2
          · have hnot : ¬ membershipCount g+1 ≤ k := by dsimp [a] at ha₀; omega
            have hz : a = 0 := Nat.eq_zero_of_not_pos ha₀
            simp [bitTransition, hnot, hz]
      · have hchoose : m.choose a = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge ha)
        rw [hchoose, Nat.cast_zero, zero_div, zero_mul]
        cases hb : b
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, hcap, ite_true]
          have hchoose' : (m-1).choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose', a]
        · simp only [ite_true]
          have hchoose' : (m-1).choose (k - (membershipCount g+1)) = 0 := by
            apply Nat.choose_eq_zero_of_lt
            dsimp [a] at ha
            omega
          simp [hchoose']
    · have hh : ¬ membershipCount g + (if b then 1 else 0) ≤ k := by omega
      simp [hcap, hh]

theorem uniform_trace_full (M k : ℕ) (hk : k ≤ M) (h : Fin M → Bool) :
    finiteTraceMass (fun i g => bitTransition (((k-membershipCount g : ℕ) : ℝ) / (M-i : ℕ))) M h =
      if membershipCount h = k then ((M.choose k : ℝ)⁻¹) else 0 := by
  rw [uniform_trace_mass M k hk M le_rfl, Nat.sub_self]
  by_cases he : membershipCount h = k
  · simp [he, one_div]
  · by_cases hl : membershipCount h ≤ k
    · have hz : 0 < k-membershipCount h := by omega
      simp [he, hl, Nat.choose_eq_zero_of_lt hz]
    · simp [he, hl]

end WindowCompare
