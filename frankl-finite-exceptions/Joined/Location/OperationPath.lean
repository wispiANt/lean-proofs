module

public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

namespace Location

open Finset Window

/-- Iterating a sequence of positive averaging operators on possibly
different finite row spaces. -/
noncomputable def operationPath {Ω : ℕ → Type*}
    (op : (j : ℕ) → (Ω j → ℝ) → Ω (j+1) → ℝ) (f : Ω 0 → ℝ) (j : ℕ) : Ω j → ℝ :=
  Nat.rec f (fun j g => op j g) j

/-- At every point of a path the targeted operations dominate the
uniform path. Their L¹ distance is the mean gain and is at most the
total mean gain at the end of the path. -/
theorem operation_path_l1_le_of_class {Ω : ℕ → Type*} (S : (j : ℕ) → Finset (Ω j))
    (op op₀ : (j : ℕ) → (Ω j → ℝ) → Ω (j+1) → ℝ)
    (f : Ω 0 → ℝ) (n : ℕ) (P : (j : ℕ) → (Ω j → ℝ) → Prop)
    (hf : P 0 f) (hP : ∀ j g, P j g → P (j+1) (op j g))
    (hP₀ : ∀ j g, P j g → P (j+1) (op₀ j g))
    (hmono : ∀ j g h, (∀ a ∈ S j, g a ≤ h a) → ∀ a ∈ S (j+1), op j g a ≤ op j h a)
    (hdom : ∀ j g, P j g → ∀ a ∈ S (j+1), op₀ j g a ≤ op j g a)
    (hmean : ∀ j g, expectation (S (j+1)) (op₀ j g) = expectation (S j) g) :
    ∀ j ≤ n,
      expectation (S j) (fun a => |operationPath op f j a-operationPath op₀ f j a|) ≤
        expectation (S n) (operationPath op f n)-expectation (S 0) f := by
  have hTarget (j : ℕ) : P j (operationPath op f j) := by
    induction j with
    | zero => exact hf
    | succ j ih => exact hP j _ ih
  have hUniform (j : ℕ) : P j (operationPath op₀ f j) := by
    induction j with
    | zero => exact hf
    | succ j ih => exact hP₀ j _ ih
  have horder (j : ℕ) : ∀ a ∈ S j, operationPath op₀ f j a ≤ operationPath op f j a := by
    induction j with
    | zero => intro a _; exact le_rfl
    | succ j ih =>
      intro a ha
      exact (hdom j (operationPath op₀ f j) (hUniform j) a ha).trans
        (hmono j (operationPath op₀ f j) (operationPath op f j) ih a ha)
  have hUm (j : ℕ) : expectation (S j) (operationPath op₀ f j) = expectation (S 0) f := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hmean j (operationPath op₀ f j)).trans ih
  have hMonoE {j : ℕ} {g h : Ω j → ℝ} (hh : ∀ a ∈ S j, g a ≤ h a) :
      expectation (S j) g ≤ expectation (S j) h :=
    div_le_div_of_nonneg_right (sum_le_sum hh) (by positivity)
  have ht : Monotone (fun j => expectation (S j) (operationPath op f j)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [← hmean j (operationPath op f j)]
    exact hMonoE (hdom j (operationPath op f j) (hTarget j))
  intro j hj
  have hEq :
      expectation (S j) (fun a => |operationPath op f j a-operationPath op₀ f j a|) =
      expectation (S j) (operationPath op f j)-expectation (S j) (operationPath op₀ f j) := by
    unfold expectation
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun a ha => abs_of_nonneg (sub_nonneg.mpr (horder j a ha))
  rw [hEq,hUm]
  exact sub_le_sub_right (ht hj) _


theorem operation_path_l1_le {Ω : ℕ → Type*} (S : (j : ℕ) → Finset (Ω j))
    (op op₀ : (j : ℕ) → (Ω j → ℝ) → Ω (j+1) → ℝ)
    (f : Ω 0 → ℝ) (n : ℕ)
    (hmono : ∀ j g h, (∀ a ∈ S j, g a ≤ h a) → ∀ a ∈ S (j+1), op j g a ≤ op j h a)
    (hdom : ∀ j g, ∀ a ∈ S (j+1), op₀ j g a ≤ op j g a)
    (hmean : ∀ j g, expectation (S (j+1)) (op₀ j g) = expectation (S j) g) :
    ∀ j ≤ n,
      expectation (S j) (fun a => |operationPath op f j a-operationPath op₀ f j a|) ≤
        expectation (S n) (operationPath op f n)-expectation (S 0) f :=
  operation_path_l1_le_of_class S op op₀ f n (fun _ _ => True) trivial
    (by simp) (by simp) hmono (fun j g _ => hdom j g) hmean

end Location
