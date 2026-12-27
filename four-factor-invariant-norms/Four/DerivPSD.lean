module

public import UI4.Gram
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Real Gram certificates on finite prefixes of sequences. -/
open Finset UI4.Gram
namespace UI4.Deriv
noncomputable section
abbrev RMat := ℕ → ℕ → ℝ
def Symm (M : RMat) := ∀ i j, M i j = M j i
def PSD (d : ℕ) (M : RMat) :=
  ∀ f : ℕ → ℝ, 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, f i * f j * M i j

lemma PSD.congr {d : ℕ} {M N : RMat} (h : PSD d M)
    (e : ∀ i < d, ∀ j < d, M i j = N i j) : PSD d N := by
  intro f
  convert h f using 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [e i (mem_range.mp hi) j (mem_range.mp hj)]

lemma split₀ (d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (d+1), f i) = f 0 + ∑ i ∈ range d, f (i+1) := by
  rw [sum_range_succ',add_comm]

def cons (z : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => z
  | i+1 => f i

lemma PSD.tail {d : ℕ} {M : RMat} (h : PSD (d+1) M) :
    PSD d (fun i j => M (i+1) (j+1)) := by
  intro f
  simpa only [split₀,cons,zero_mul,mul_zero,sum_const_zero,zero_add] using
    h (cons 0 f)

lemma PSD.diff {d : ℕ} {M : RMat} (h : PSD (d+1) M) (c : ℕ → ℝ) :
    PSD d (fun i j => M (i+1) (j+1) - c i * M 0 (j+1) - c j * M (i+1) 0 +
      c i * c j * M 0 0) := by
  intro f
  let z := -∑ i ∈ range d, f i * c i
  have t := h (cons z f)
  simp only [split₀,cons] at t
  have e (i j : ℕ) : f i * f j * (M (i+1) (j+1) - c i * M 0 (j+1) -
      c j * M (i+1) 0 + c i * c j * M 0 0) =
      f i * f j * M (i+1) (j+1) - (f i*c i)*(f j*M 0 (j+1)) -
      (f i*M (i+1) 0)*(f j*c j) + (f i*c i)*(f j*c j)*M 0 0 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum]
  simp only [mul_assoc z,mul_assoc (f _) z,sum_add_distrib,← mul_sum] at t
  simp only [show ∀ i, f i * (z * M (i+1) 0) = z * (f i * M (i+1) 0) from fun i => by ring,
    ← mul_sum] at t
  unfold z at t
  convert t using 1
  ring

def entry (A : Table) (i j : ℕ) := (A[i]?.getD [])[j]?.getD (0 : ℤ)
def dot (d : ℕ) (A : Table) (M : RMat) :=
  ∑ i ∈ range d, ∑ j ∈ range d, (entry A i j : ℝ) * M i j
def schur (p : ℤ) (row : List ℤ) (rest : Table) :=
  rest.map fun v => List.zipWith (fun x y => p*x - v.headD 0 * y) v.tail row

def Good (d : ℕ) (A : Table) := A.length = d ∧ (∀ v ∈ A, v.length = d) ∧
  ∀ i < d, ∀ j < d, entry A i j = entry A j i

lemma matrix_entry (d : ℕ) (r : List ℤ) {i j : ℕ} (hi : i < d) (hj : j < d) :
    entry (matrix d r) i j =
    r[(sizeTri d - sizeTri (d-min i j)) + (max i j - min i j)]?.getD 0 := by
  simp only [entry,matrix,List.getElem?_map,List.getElem?_range hi,List.getElem?_range hj,
    Option.map_some,Option.getD_some]

lemma good_matrix (d : ℕ) (r : List ℤ) : Good d (matrix d r) := by
  refine ⟨by simp [matrix],?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    simp
  intro i hi j hj
  rw [matrix_entry d r hi hj,matrix_entry d r hj hi,min_comm,max_comm]

lemma schur_entry {d : ℕ} {p : ℤ} {row : List ℤ} {rest : Table}
    (hd : Good (d+1) ((p::row)::rest)) (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) :
    entry (schur p row rest) i j =
    p * entry ((p::row)::rest) (i+1) (j+1) -
    entry ((p::row)::rest) (i+1) 0 * entry ((p::row)::rest) 0 (j+1) := by
  have a : i < rest.length := by simpa [show rest.length = d from Nat.succ.inj hd.1] using hi
  have b : j+1 < (rest[i]).length := by
    rw [hd.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem a))]
    omega
  have c : j < row.length := by
    rw [Nat.succ.inj (hd.2.1 _ (List.mem_cons_self ..))]
    exact hj
  have e (x : List ℤ) : x.headD 0 = x[0]?.getD 0 := by cases x <;> rfl
  simp only [entry,schur,List.getElem?_map,List.getElem?_eq_getElem a,
    Option.map_some,Option.getD_some,List.getElem?_zipWith,List.getElem?_tail,
    List.getElem?_eq_getElem b,List.getElem?_eq_getElem c,List.getElem?_cons_succ,e,
    List.getElem?_cons_zero]

lemma schur_good {d : ℕ} {p : ℤ} {row : List ℤ} {rest : Table}
    (hd : Good (d+1) ((p::row)::rest)) : Good d (schur p row rest) := by
  refine ⟨by simpa [schur] using Nat.succ.inj hd.1,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    simp [hd.2.1 x (List.mem_cons_of_mem _ hx),
      Nat.succ.inj (hd.2.1 _ (List.mem_cons_self ..))]
  intro i hi j hj
  rw [schur_entry hd i hi j hj,schur_entry hd j hj i hi,
    hd.2.2 (i+1) (by omega) (j+1) (by omega),
    hd.2.2 (i+1) (by omega) 0 (by omega),hd.2.2 (j+1) (by omega) 0 (by omega),mul_comm _ (entry _ 0 (j+1))]

def q (d : ℕ) (M : RMat) (f : ℕ → ℝ) :=
  ∑ i ∈ range d, ∑ j ∈ range d, f i * f j * M i j

lemma schur_id {d : ℕ} {A B : Table} (hd : Good (d+1) A) (M : RMat)
    (e : ∀ i < d, ∀ j < d, entry B i j = entry A 0 0 * entry A (i+1) (j+1) -
      entry A (i+1) 0 * entry A 0 (j+1)) :
    (entry A 0 0 : ℝ) * dot (d+1) A M =
      q (d+1) M (fun i => entry A 0 i) + dot d B (fun i j => M (i+1) (j+1)) := by
  unfold dot q
  simp only [mul_sum]
  simp only [split₀]
  simp only [← mul_assoc]
  conv_rhs => rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [hd.2.2 (i+1) (by simpa using hi) 0 (by omega),add_assoc,← sum_add_distrib]
  congr 1
  · ring
  refine sum_congr rfl fun j hj => ?_
  rw [e i (mem_range.mp hi) j (mem_range.mp hj),hd.2.2 (i+1) (by simpa using hi) 0 (by omega)]
  push_cast
  ring

lemma polar (d : ℕ) (M : RMat) (f g : ℕ → ℝ) (r : ℝ) :
    q d M (fun i => f i + r*g i) = q d M f + r *
    (∑ i ∈ range d, ∑ j ∈ range d, (f i*g j + g i*f j) * M i j) + r^2*q d M g := by
  simp only [q,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma split_zero {d : ℕ} {M : RMat} (h : PSD d M) (f g : ℕ → ℝ)
    (hf : q d M f = 0) (hg : q d M g = 0) (r : ℝ) :
    q d M (fun i => f i + r*g i) = 0 := by
  have a : 0 ≤ q d M (fun i => f i + 1*g i) := h _
  have b : 0 ≤ q d M (fun i => f i + (-1)*g i) := h _
  simp only [polar,hf,hg,mul_zero,zero_add,add_zero] at a b ⊢
  rw [show (∑ i ∈ range d, ∑ j ∈ range d, (f i*g j + g i*f j) * M i j) = 0
    by linarith only [a,b], mul_zero]

lemma pivot_sound {d : ℕ} {A : Table} {M : RMat} (hd : Good d A) (h : PSD d M)
    (ok : pivots d A = true) :
    0 ≤ dot d A M ∧ (dot d A M = 0 → ∀ g, q d M g = 0) := by
  induction d generalizing A M with
  | zero => simp [dot,q]
  | succ d ih =>
    match A with
    | [] => simp [pivots] at ok
    | []::_ => simp [pivots] at ok
    | (p::row)::rest =>
      let A := (p::row)::rest
      simp only [pivots,Bool.and_eq_true,decide_eq_true_eq] at ok
      have hp : 0 < (entry A 0 0 : ℝ) := by
        change 0 < (p : ℝ)
        exact_mod_cast ok.1
      have e := schur_id hd M (B := schur p row rest) (schur_entry hd)
      obtain ⟨t,u⟩ := ih (schur_good hd) h.tail ok.2
      let f : ℕ → ℝ := fun i => entry A 0 i
      have a : 0 ≤ q (d+1) M f := h f
      refine ⟨nonneg_of_mul_nonneg_right (e.symm ▸ add_nonneg a t) hp,?_⟩
      intro z g
      rw [z,mul_zero] at e
      obtain ⟨hf,ht⟩ := (add_eq_zero_iff_of_nonneg a t).mp e.symm
      let r := g 0 / f 0
      let l := fun i => g (i+1) - r*f (i+1)
      have hl : q (d+1) M (cons 0 l) = 0 := by
        simpa only [q,split₀,cons,zero_mul,mul_zero,sum_const_zero,zero_add] using u ht l
      have eq : g = fun i => cons 0 l i + r * f i := by
        funext i
        cases i with
        | zero => rw [cons,zero_add,show r = _ from rfl,div_mul_cancel₀ _ hp.ne']
        | succ i => exact (sub_add_cancel _ _).symm
      exact eq.symm ▸ split_zero h _ _ hl hf r
