module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace Recht
open Finset
noncomputable section
set_option maxHeartbeats 3000000

variable {n : ℕ}
abbrev rest (j : Fin n) := univ.erase j
def t (n : ℕ) : ℝ := 1/n
def b (n : ℕ) : ℝ := (n-3 : ℝ)/(n-2 : ℝ)
def d (i j : Fin n) : ℝ := if i = j then 1 else 0
def u (i j k : Fin n) := d i k + d j k
def edge (i j k l : Fin n) := d i k*d j l + d i l*d j k
def sep (i j k l : Fin n) : ℝ :=
  if i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l then 1 else 0
def minus (i j k l : Fin n) := b n * (u i j k + u i j l - 4*t n)
def plus (i j k l : Fin n) := sep i j k l + minus i j k l

lemma sep_eq {i j k l : Fin n} (h : i ≠ j) (g : k ≠ l) :
    sep i j k l = 1 - (u i j k + u i j l) + edge i j k l := by
  unfold sep u d edge d
  split_ifs <;> first | norm_num1; done | grind

lemma minus_diag {i j l : Fin n} (h : i ≠ j) (g : l ≠ j) :
    minus j i j l = b n * (d i l + (1-4*t n)) := by
  unfold minus
  congr 1
  simp [u,d,h,g.symm]
  ring

lemma minus_gram (hn : 5 ≤ n) (i j k l : Fin n) :
    minus i j k l = b n * ∑ a, (u i j a - 2*t n)*(u k l a - 2*t n) := by
  unfold minus
  congr 1
  simp only [u,add_mul,sub_mul,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  simp [d,ite_mul,mul_ite]
  unfold t
  have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp
  ring

def feature (i j a c : Fin n) :=
  edge i j a c - (u i j a + u i j c)/((n:ℝ)-2)
def remnant (n : ℕ) := 1-4*t n*b n-4/((n:ℝ)-2)^2

lemma remnant_pos (hn : 5 ≤ n) : 0 ≤ remnant n := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hd : (0:ℝ) < n-2 := by linarith
  unfold remnant t b
  field_simp
  have : 0 ≤ (n:ℝ)-5 := by linarith
  linarith [sq_nonneg ((n:ℝ)-5),pow_nonneg this 3]

lemma off_sum {M : Type*} [AddCommGroup M] (j : Fin n) (f : Fin n → M) :
    ∑ i ∈ rest j, f i = ∑ i, f i - f j :=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ j))

lemma edge_sum {i j : Fin n} (h : i ≠ j) (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ c ∈ rest a, edge i j a c * f a c = f i j + f j i := by
  simp only [off_sum,edge,d,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_sub_distrib]
  simp [sum_ite_irrel,h.symm]

lemma inc_sum (i j k l : Fin n) :
    ∑ a, ∑ c ∈ rest a, (u i j a + u i j c)*(u k l a + u k l c) =
      2*((n:ℝ)-2)*(u i j k + u i j l)+8 := by
  simp only [off_sum]
  simp only [add_mul,mul_add,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [u,d,ite_mul,mul_ite,sum_add_distrib,add_mul,mul_add]
  split_ifs <;> ring

/-- The symmetric edge indicator with its incidence component removed gives
a Gram representation up to a nonnegative constant kernel. -/
lemma plus_gram (hn : 5 ≤ n) {i j k l : Fin n} (h : i ≠ j) (g : k ≠ l) :
    plus i j k l = remnant n + (1/2:ℝ) *
      ∑ a, ∑ c ∈ rest a, feature i j a c * feature k l a c := by
  have e (a c : Fin n) : feature i j a c * feature k l a c =
      edge i j a c * edge k l a c -
      edge i j a c * (u k l a + u k l c) / ((n:ℝ)-2) -
      edge k l a c * (u i j a + u i j c) / ((n:ℝ)-2) +
      (u i j a + u i j c)*(u k l a + u k l c) / ((n:ℝ)-2)^2 := by
    unfold feature
    rw [div_eq_mul_inv _ (_^2),← inv_pow]
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_div,edge_sum h,edge_sum g,inc_sum,
    plus,sep_eq h g,minus,remnant]
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hd : (0:ℝ) < n-2 := by linarith
  unfold b t u edge
  have ds (x y : Fin n) : d x y = d y x := by simp [d,eq_comm]
  rw [ds k i,ds k j,ds l i,ds l j]
  field_simp
  ring
