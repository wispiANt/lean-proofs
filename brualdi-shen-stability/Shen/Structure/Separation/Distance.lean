module

public import Shen.Structure.Staircase.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace BrualdiShen.Separation
open Finset Staircase
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]
variable {m n : ℕ} {A : Board m n} {γ : ℝ}

theorem avg_comm (f : I → J → ℝ) :
    avg (fun i => avg fun j => f i j) = avg (fun j => avg fun i => f i j) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_filter (p : I → Prop) [DecidablePred p] :
    avg (fun i => if p i then 1 else 0) =
      ((univ.filter p).card : ℝ) / Fintype.card I := by
  simp only [avg,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

def mismatch (A : Board m n) (i j : Fin m) (x : Fin n) : ℝ :=
  if A i x = A j x then 0 else 1

def rho (A : Board m n) (i j : Fin m) : ℝ := avg (mismatch A i j)

theorem rho_triangle (A : Board m n) (i j k : Fin m) :
    rho A i k ≤ rho A i j + rho A j k := by
  unfold rho
  rw [← avg_add]
  apply avg_le
  intro x
  unfold mismatch
  split_ifs <;> first | solve | norm_num | (exfalso; grind)

theorem rho_symm (A : Board m n) (i j : Fin m) : rho A i j = rho A j i := by
  have e : mismatch A i j = mismatch A j i := by
    funext x
    by_cases h : A i x = A j x
    · simp [mismatch,h]
    simp [mismatch,h,Ne.symm h]
  rw [rho,rho,e]

theorem mean_rho (h : Balanced A) (hn : 0 < n) (i : Fin m) :
    avg (fun j => rho A i j) = 1/2 := by
  have : Nonempty (Fin m) := ⟨i⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold rho
  rw [avg_comm]
  have col (x : Fin n) : avg (fun j => mismatch A i j x) = 1/2 := by
    have eq (j) : mismatch A i j x = 1/2 - ((A i x : ℝ) / 2) * A j x := by
      rcases h.signs i x with e | e <;> rcases h.signs j x with d | d <;>
        norm_num [mismatch,e,d]
    have hz : avg (fun j => (A j x : ℝ)) = 0 := by
      unfold avg
      rw [← Int.cast_sum,h.cols,Int.cast_zero,zero_div]
    simp only [eq,avg_sub,avg_const,avg_mul,hz,mul_zero,sub_zero]
  simp only [col,avg_const]

def disagree (A : Board m n) (i j : Fin m) (x y z : Fin n) : ℝ :=
  if A i x * A i y = A j x * A j y ∧ A i x * A i z = A j x * A j z then 0 else 1

private theorem diff_neg {a b : ℤ} (ha : IsSign a) (hb : IsSign b) (e : a ≠ b) :
    a = -b := by unfold IsSign at *; omega

private theorem bound_draw (hs : ∀ i x, IsSign (A i x)) (i j : Fin m) (x y z : Fin n) :
    disagree A i j x y z ≤ mismatch A i j x + mismatch A i j y + mismatch A i j z ∧
    disagree A i j x y z ≤
      (1 - mismatch A i j x) + (1 - mismatch A i j y) + (1 - mismatch A i j z) := by
  by_cases a : A i x = A j x <;> by_cases b : A i y = A j y <;>
    by_cases c : A i z = A j z
  · norm_num [disagree,mismatch,a,b,c]
  all_goals
    try
      have ax := diff_neg (hs i x) (hs j x) a
      have by' := diff_neg (hs i y) (hs j y) b
      have cz := diff_neg (hs i z) (hs j z) c
      simp only [mismatch,a,b,c,↓reduceIte]
      norm_num [disagree,ax,by',cz]
  all_goals simp only [mismatch,a,b,c,↓reduceIte]; unfold disagree; split <;> norm_num

theorem avg_disagree (hs : ∀ i x, IsSign (A i x)) (hn : 0 < n) (i j : Fin m) :
    avg (fun x => avg fun y => avg fun z => disagree A i j x y z) ≤
      3 * min (rho A i j) (1 - rho A i j) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have aux (d : Fin n → ℝ) (h : ∀ x y z, disagree A i j x y z ≤ d x + d y + d z) :
      avg (fun x => avg fun y => avg fun z => disagree A i j x y z) ≤ 3 * avg d := by
    refine (avg_le (fun x => avg_le (fun y => avg_le (h x y)))).trans ?_
    simp only [avg_add,avg_const]
    linarith
  have h₁ := aux (mismatch A i j) (fun x y z => (bound_draw hs i j x y z).1)
  have h₂ := aux (fun x => 1 - mismatch A i j x) (fun x y z => (bound_draw hs i j x y z).2)
  rw [avg_sub,avg_const] at h₂
  rcases min_choice (rho A i j) (1 - rho A i j) with e | e
  · rw [e]; exact h₁
  rw [e]; exact h₂

end BrualdiShen.Separation
