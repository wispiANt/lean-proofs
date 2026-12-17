module

public import Chet.Series

@[expose] public section

open Finset
namespace Chet
noncomputable section

private def advance (m : ℕ) (a : ℝ) (k : ℕ) (prev : ℕ → ℝ × ℝ) : ℝ × ℝ :=
  if k = 0 then (1, 1) else
    let x := m*((k+1 : ℝ)-a*(∑ j ∈ range k, (k-j : ℝ)*(prev j).2)) / ((m : ℝ)-k)
    let y := k*x + ∑ i ∈ range (k-1),
      ((m : ℝ)*(i+1)+(k : ℝ)-(i+1))*(prev (k-(i+1))).1*(prev (i+1)).2
    (x, -(y / (m*k)))

private def solution (m : ℕ) (a : ℝ) : ℕ → ℝ × ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ × ℝ) fun k ih =>
    advance m a k fun j => if h : j < k then ih j h else (0,0)

theorem recurrence_exists (m : ℕ) (a : ℝ) : ∃ s g, Recurrence m a s g := by
  let f := solution m a
  have eq (k : ℕ) : f k = advance m a k (fun j => if j < k then f j else (0,0)) := by
    unfold f solution
    rw [WellFounded.fix_eq]
    simp only [dite_eq_ite]
  have e0 : f 0 = (1,1) := by rw [eq]; simp [advance]
  refine ⟨fun j => (f j).1, fun j => (f j).2, by simp [e0], by simp [e0], ?_⟩
  intro k hk hm
  let p := fun j => if j < k then f j else (0,0)
  have e1 : (∑ j ∈ range k, (k-j : ℝ)*(p j).2) =
      ∑ j ∈ range k, (k-j : ℝ)*(f j).2 := by
    apply sum_congr rfl
    intro j hj
    simp [p,mem_range.mp hj]
  have e2 : (∑ i ∈ range (k-1),
      ((m : ℝ)*(i+1)+(k : ℝ)-(i+1))*(p (k-(i+1))).1*(p (i+1)).2) =
       ∑ i ∈ range (k-1),
      ((m : ℝ)*(i+1)+(k : ℝ)-(i+1))*(f (k-(i+1))).1*(f (i+1)).2 := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [p,show k-(i+1) < k by omega,show i+1 < k by omega]
  have en : (m : ℝ)-k ≠ 0 := (sub_pos.mpr (by exact_mod_cast hm)).ne'
  have ep : (m : ℝ)*k ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have step : f k = advance m a k p := eq k
  simp only [step, advance, ite_eq_right hk.ne', e1, e2, neg_neg, mul_div_cancel₀ _ en, mul_div_cancel₀ _ ep,
    and_self]

end
end Chet
