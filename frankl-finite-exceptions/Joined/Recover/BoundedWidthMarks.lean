module

public import Joined.Recover.BoundedWidthWitness

@[expose] public section

open Finset

namespace Window.Recover

/-- The mark of an end label is the total price of cuts containing it. -/
noncomputable def endMark {q : ℕ} (cuts : Fin q → ℕ) (price : Fin q → ℝ)
    (label : ℕ) : ℝ :=
  ∑ j, if label < cuts j then price j else 0

theorem endMark_antitone {q : ℕ} (cuts : Fin q → ℕ) (price : Fin q → ℝ)
    (hp : ∀ j, 0 ≤ price j) : Antitone (endMark cuts price) := by
  intro x y h
  unfold endMark
  apply sum_le_sum
  intro j _
  by_cases hy : y < cuts j
  · simp [hy,h.trans_lt hy]
  · by_cases hx : x < cuts j
    · simp [hy,hx,hp j]
    · simp [hy,hx]

theorem endMark_interval {q : ℕ} (cuts : Fin q → ℕ) (price : Fin q → ℝ)
    (hp : ∀ j, 0 ≤ price j) (x : ℕ) :
    0 ≤ endMark cuts price x ∧ endMark cuts price x ≤ ∑ j, price j := by
  unfold endMark
  constructor
  · exact sum_nonneg fun j _ => by split_ifs <;> simp [hp]
  · exact sum_le_sum fun j _ => by split_ifs <;> simp [hp]

theorem endMark_terminal {q : ℕ} (cuts : Fin q → ℕ) (price : Fin q → ℝ)
    (hp : ∀ j, 0 ≤ price j) (j : Fin q) {x : ℕ} (h : x < cuts j) :
    price j ≤ endMark cuts price x := by
  have he := single_le_sum (f := fun k => if x < cuts k then price k else 0)
    (s := univ) (fun k _ => by split_ifs <;> simp [hp]) (mem_univ j)
  simpa [endMark,h] using he

/-- Finite summation by parts for the priced end prefixes. -/
theorem endMark_sum_identity {q L : ℕ} (cuts : Fin q → ℕ) (price : Fin q → ℝ)
    (f : Fin L → ℝ) :
    (∑ j, price j * ∑ x : Fin L, if x.val < cuts j then f x else 0) =
      ∑ x : Fin L, endMark cuts price x.val * f x := by
  simp only [mul_sum,endMark,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The terminal cut weights incur at most the stated loss, since their
contributions are present at every label in the two ends. -/
theorem endMark_terminal_penalty {q L r : ℕ} (cuts : Fin q → ℕ)
    (pl pr : Fin q → ℝ) (hpl : ∀ j, 0 ≤ pl j) (hpr : ∀ j, 0 ≤ pr j)
    (terminal : Fin q) (hcut : cuts terminal = L) (hL : 0 < L) (hr : 0 < r)
    {P : ℝ} (hP : 0 ≤ P)
    (hP₂ : ((∑ x : Fin L, (endMark cuts pl x.val)^2)+
      (∑ x : Fin L, (endMark cuts pr x.val)^2))/(r : ℝ) ≤ P^2) :
    pl terminal+pr terminal ≤ Real.sqrt (2/((L : ℝ)/r))*P := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply bounded_width_terminal_price (div_pos hL' hr') hP
  have hS (p : Fin q → ℝ) (hp : ∀ j, 0 ≤ p j) :
      (L : ℝ)*(p terminal)^2 ≤ ∑ x : Fin L, (endMark cuts p x.val)^2 := by
    calc
      _ = ∑ _ : Fin L, (p terminal)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun x _ => by
        have hxt : x.val < cuts terminal := by rw [hcut]; exact x.isLt
        have hx := endMark_terminal cuts p hp terminal hxt
        nlinarith only [mul_le_mul hx hx (hp _) ((endMark_interval cuts p hp _).1)]
  have h := add_le_add (hS pl hpl) (hS pr hpr)
  calc
    _ = ((L : ℝ)*(pl terminal)^2+(L : ℝ)*(pr terminal)^2)/r := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right h hr'.le).trans hP₂

end Window.Recover
