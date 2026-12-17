module

public import Chet.LargeDefs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section
noncomputable section
namespace Chet.Large
open Finset

abbrev Triple := ℝ × ℝ × ℝ
def param (m : ℕ) (h t : ℝ) := 1+h*(1+(m-1:ℝ)*t)
def denom (h : ℝ) (i : ℕ) := 1-i*h-h
def num (a h : ℝ) (i : ℕ) (x : Triple) := (1-i*h+h)*x.1+a*x.2.2
def clamp (d x : ℝ) := min d (max 0 x)
def chooseU (a h t : ℝ) (L : ℕ → ℝ) (i : ℕ) (x : ℕ → Triple) :=
  if i = 1 then t else
    clamp (21/20*L i) (num a h (i-1) (x (i-1)) / denom h (i-1))
def update (a h t : ℝ) (L : ℕ → ℝ) (i : ℕ) (x : ℕ → Triple) : Triple :=
  if i = 0 then (0,0,1) else
    let u := chooseU a h t L i x
    let w := i*u + ∑ j ∈ range (i-1), (x (j+1)).1*(x (i-(j+1))).2.1
    let e := cross (fun j => (x j).2.2) (fun j => (x j).2.1) i
    (u,w,-(h*(1-w+e)/i))

def path (m : ℕ) (h : ℝ) (L : ℕ → ℝ) (t : ℝ) (i : ℕ) : Triple :=
  update (param m h t) h t L i (fun j => if _ : j < i then path m h L t j else (0,0,0))
termination_by i

variable {m : ℕ} {h t : ℝ} {L : ℕ → ℝ}

theorem path_eq (i : ℕ) :
    path m h L t i = update (param m h t) h t L i (path m h L t) := by
  rw [path]
  by_cases hi : i = 0
  · simp [update,hi]
  have r : i-1 < i := by omega
  have d : ∀ j ∈ range (i-1), j+1 < i ∧ i-(j+1) < i := by
    intro j hj
    simp at hj
    omega
  unfold update chooseU cross
  simp only [ite_eq_right hi,dite_eq_left r]
  have f : ∀ j ∈ range (i-1),
      (if _ : j+1 < i then path m h L t (j+1) else (0,0,0)) = path m h L t (j+1) :=
    fun j hj => dite_eq_left (d j hj).1
  have g : ∀ j ∈ range (i-1),
      (if _ : i-(j+1) < i then path m h L t (i-(j+1)) else (0,0,0)) = path m h L t (i-(j+1)) :=
    fun j hj => dite_eq_left (d j hj).2
  congr 3
  · apply sum_congr rfl
    intro j hj
    rw [f j hj,g j hj]
  · congr 3
    · congr 2
      apply sum_congr rfl
      intro j hj
      rw [f j hj,g j hj]
    · apply sum_congr rfl
      intro j hj
      rw [f j hj,g j hj]

theorem continuous_param : Continuous (param m h) := by
  unfold param
  exact continuous_const.add (continuous_const.mul
    (continuous_const.add (continuous_const.mul continuous_id)))

theorem continuous_num (i : ℕ) {x : ℝ → Triple} (hx : Continuous x) :
    Continuous (fun t => num (param m h t) h i (x t)) :=
  (continuous_const.mul hx.fst).add (continuous_param.mul hx.snd.snd)

theorem continuous_path (i : ℕ) : Continuous (fun t => path m h L t i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    simp only [path_eq (m:=m) (h:=h) (L:=L) i]
    by_cases hi : i = 0
    · simp [update,hi,continuous_const]
    have u : Continuous (fun t => chooseU (param m h t) h t L i (path m h L t)) := by
      unfold chooseU
      by_cases a : i = 1
      · simp [a]; exact continuous_id
      simp only [ite_eq_right a]
      exact continuous_const.min (continuous_const.max
        ((continuous_num (m:=m) (h:=h) (i-1) (ih (i-1) (by omega))).div_const _))
    have r : Continuous (fun t => ∑ j ∈ range (i-1),
        (path m h L t (j+1)).1*(path m h L t (i-(j+1))).2.1) := by
      apply continuous_finsetSum
      intro j hj
      simp at hj
      exact (ih _ (by omega)).fst.mul (ih _ (by omega)).snd.fst
    have e : Continuous (fun t => cross (fun j => (path m h L t j).2.2)
        (fun j => (path m h L t j).2.1) i) := by
      unfold cross
      apply continuous_finsetSum
      intro j hj
      simp at hj
      exact (ih _ (by omega)).snd.snd.mul (continuous_const.sub (ih _ (by omega)).snd.fst)
    simp only [update,ite_eq_right hi]
    have w := (continuous_const (y:=(i:ℝ))).mul u |>.add r
    exact u.prodMk (w.prodMk ((continuous_const.mul
      ((continuous_const.sub w).add e)).div_const _).neg)

def Flow (m : ℕ) (h : ℝ) (L : ℕ → ℝ) (t : ℝ) (X : ℕ → Triple) : Prop :=
  ∀ i, X i = update (param m h t) h t L i X

variable {X : ℕ → Triple}

theorem Flow.zero (s : Flow m h L t X) : X 0 = (0,0,1) := by
  rw [s 0]
  simp [update]

theorem Flow.one (s : Flow m h L t X) : (X 1).1 = t := by
  rw [s 1]
  simp [update,chooseU]

theorem Flow.next (s : Flow m h L t X) (i : ℕ) (hi : 0 < i) :
    (X (i+1)).1 = clamp (21/20*L (i+1)) (num (param m h t) h i (X i)/denom h i) := by
  rw [s (i+1)]
  simp [update,chooseU,hi.ne']

theorem Flow.log (s : Flow m h L t X) (n : ℕ) :
    LogDeriv (fun j => (X j).1) (fun j => (X j).2.1) n := by
  intro i hi _
  dsimp only
  rw [s i]
  simp only [update,ite_eq_right hi.ne']

theorem Flow.root (s : Flow m h L t X) (n : ℕ) :
    RootStep h (fun j => (X j).2.2) (fun j => (X j).2.1) n := by
  intro i hi _
  dsimp only
  rw [s i]
  simp only [update,ite_eq_right hi.ne',neg_neg]
  rw [mul_comm,div_mul_cancel₀ _ (show (i:ℝ) ≠ 0 by positivity)]
