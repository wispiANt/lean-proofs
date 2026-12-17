module

public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chet
noncomputable section
open Finset

/-- The thesis parameter c_j is h (j+1). In particular the summand depends
on the dummy index j, as required by the examples and row normalization. -/
def border (h : ℕ → ℝ) (i : ℕ) : ℝ := 1 - ∑ j ∈ range (i+1), h j

theorem border_corrected (h : ℕ → ℝ) (i : ℕ) :
    border h i = 1 - h 0 - ∑ j ∈ range i, h (j+1) := by
  rw [border, sum_range_succ']
  ring

def corner (m : ℕ) (h : ℕ → ℝ) : ℝ := 1 - ∑ i ∈ range m, border h i

abbrev Square (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℝ

def fill (m : ℕ) (h b : ℕ → ℝ) : Square m :=
  Matrix.of fun i j =>
    if j.val = 0 then b i.val
    else if i.val = m then b (m-j.val)
    else if j.val ≤ i.val+1 then h (i.val+1-j.val) else 0

def matrix (m : ℕ) (h : ℕ → ℝ) : Square m :=
  fill m h (fun i => if i = m then corner m h else border h i)

def truncation (m k : ℕ) (h : ℕ → ℝ) : Square m :=
  fill m (fun j => if j < k then h j else 0)
    (fun j => if j < k then border h j else 0)

/-- Construction 4.27 with m = n - 1. The trace is taken after raising
the truncated matrix to the kth power. -/
def Construction (m : ℕ) (h : ℕ → ℝ) : Prop :=
  0 < h 0 ∧ (h 0)^m = ((m:ℝ)+1)⁻¹ ∧
  ∀ k : ℕ, 0 < k → k < m →
    h k = (1 - Matrix.trace (truncation m k h ^ k)) /
      ((k:ℝ) * ((m:ℝ)-k) * h 0 ^ (k-1))

def Conjecture437 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ h : ℕ → ℝ, Construction (n-1) h →
    ∀ i j, 0 ≤ matrix (n-1) h i j

theorem entrywise {m : ℕ} {h : ℕ → ℝ} (hh : ∀ j < m, 0 ≤ h j)
    (hb : ∀ i < m, 0 ≤ border h i) (hc : 0 ≤ corner m h) :
    ∀ i j, 0 ≤ matrix m h i j := by
  intro i j
  simp only [matrix,fill,Matrix.of_apply]
  split_ifs <;> first | exact hc | exact hb _ (by omega) | exact hh _ (by omega) | exact le_rfl

theorem truncation_congr {m k : ℕ} {h g : ℕ → ℝ} (e : ∀ i < k, h i = g i) :
    truncation m k h = truncation m k g := by
  unfold truncation
  congr 1
  · funext i
    split_ifs with hi
    · exact e i hi
    · rfl
  · funext i
    split_ifs with hi
    · unfold border
      congr 1
      exact sum_congr rfl fun j hj => e j (by simp at hj; omega)
    · rfl

theorem unique {m : ℕ} {h g : ℕ → ℝ} (hm : 0 < m)
    (hh : Construction m h) (hg : Construction m g) :
    ∀ k < m, h k = g k := by
  have e : h 0 = g 0 := by
    rcases lt_trichotomy (h 0) (g 0) with l|l|l
    · have f := pow_lt_pow_left₀ l hh.1.le hm.ne'
      rw [hh.2.1,hg.2.1] at f
      exact (lt_irrefl _ f).elim
    · exact l
    · have f := pow_lt_pow_left₀ l hg.1.le hm.ne'
      rw [hh.2.1,hg.2.1] at f
      exact (lt_irrefl _ f).elim
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases z : k = 0
    · exact z.symm ▸ e
    rw [hh.2.2 k (by omega) hk,hg.2.2 k (by omega) hk,e,
      truncation_congr (h:=h) (g:=g) (k:=k) fun i hi => ih i hi (by omega)]

end
end Chet
