module

public import BollobasScott.RankFourFull.Schedule
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Common finite-law interface. The bit 0 is red. The feedback u is
signed and the score map takes raw covariances divided by the moment. -/
namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev State (ι : Type) := ι → Fin 2
def spin (i : ι) (s : State ι) : ℝ := if s i = 0 then 1 else -1
def flip (i : ι) (s : State ι) : State ι := fun j => if j = i then 1 - s j else s j
def reverse (s : State ι) : State ι := fun j => 1 - s j
def mean (μ f : State ι → ℝ) := ∑ s, μ s * f s
def moment (μ u : State ι → ℝ) := mean μ fun s => u s ^ 2
def cov (μ u : State ι → ℝ) (i : ι) := mean μ fun s => spin i s * u s
def pair (μ : State ι → ℝ) (i j : ι) := mean μ fun s => spin i s * spin j s
def score (μ u : State ι → ℝ) (i : ι) := cov μ u i / moment μ u
def rates (d : ι → ℝ) := fun i => rate (d i)
def biases (d : ι → ℝ) := fun i => bias (d i)
def jump (l B : ι → ℝ) (u : State ι → ℝ) (i : ι) (s : State ι) :=
  l i * (1 + B i * spin i s * u s) / 2
def gen (l B : ι → ℝ) (u f : State ι → ℝ) (s : State ι) :=
  ∑ i, jump l B u i s * (f (flip i s) - f s)
def deriv (i : ι) (f : State ι → ℝ) (s : State ι) :=
  spin i s * (f s - f (flip i s)) / 2

structure Stationary (l B : ι → ℝ) (u μ : State ι → ℝ) : Prop where
  nn : ∀ s, 0 ≤ μ s
  mass : ∑ s, μ s = 1
  invariant : ∀ f, mean μ (gen l B u f) = 0

/-- The positive-variance case only. The graph proof treats zero feedback separately. -/
structure Fixed (u μ : State ι → ℝ) : Prop extends
    Stationary (rates (score μ u)) (biases (score μ u)) u μ where
  pos : 0 < moment μ u
  bound : ∀ s, |u s| ≤ 237/500

variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem spin_sq (i : ι) (s : State ι) : spin i s ^ 2 = 1 := by
  unfold spin; split <;> norm_num

omit [Fintype ι] in
@[simp] theorem flip_spin (i : ι) (s : State ι) : spin i (flip i s) = -spin i s := by
  have h : s i = 0 ∨ s i = 1 := by omega
  rcases h with h|h <;> norm_num [spin,flip,h]

omit [Fintype ι] in
theorem other (ij : i ≠ j) (s : State ι) : spin i (flip j s) = spin i s := by
  simp [spin,flip,ij]

omit [Fintype ι] [DecidableEq ι] in
theorem positive_jump (hl : 0 < l i) (hb : 1 ≤ B i ∧ B i ≤ 2)
    {s : State ι} (small : |u s| ≤ 237/500) : 0 < jump l B u i s := by
  have a : -(237/500) ≤ spin i s * u s := by
    unfold spin; split <;> linarith [(abs_le.mp small).1,(abs_le.mp small).2]
  unfold jump
  apply div_pos _ (by norm_num)
  apply mul_pos hl
  linarith only [hb.2,mul_le_mul_of_nonneg_left a (show 0 ≤ B i by linarith [hb.1])]

theorem Fixed.jump_pos (h : Fixed u μ) (i : ι) (s : State ι) :
    0 < jump (rates (score μ u)) (biases (score μ u)) u i s :=
  positive_jump (l := rates (score μ u)) (B := biases (score μ u)) (i := i) (u := u) (s := s) (bounds _).1 (bounds _).2.2 (h.bound s)

theorem gen_pair (ij : i ≠ j) (l B : ι → ℝ) (u : State ι → ℝ) (s : State ι) :
    gen l B u (fun t => spin i t * spin j t) s =
      -(l i + l j) * (spin i s * spin j s) - l i * B i * (spin j s * u s)
        - l j * B j * (spin i s * u s) := by
  unfold gen
  rw [← sum_subset (show ({i,j} : Finset ι) ⊆ univ from subset_univ _)
      (fun k _ hk => by
        simp only [mem_insert,mem_singleton,not_or] at hk
        simp [other (Ne.symm hk.1),other (Ne.symm hk.2)]),
    sum_insert (by simpa using ij : i ∉ ({j} : Finset ι)),sum_singleton]
  simp only [flip_spin,other ij,other ij.symm]
  unfold jump
  linarith only [congrArg (fun y => l i*B i*spin j s*u s*y) (spin_sq i s),
    congrArg (fun y => l j*B j*spin i s*u s*y) (spin_sq j s)]

theorem Stationary.pair_eq (h : Stationary l B u μ) (ij : i ≠ j) :
    (l i+l j)*pair μ i j = -(l i*B i*cov μ u j + l j*B j*cov μ u i) := by
  have a := h.invariant (fun s => spin i s * spin j s)
  have e : -(l i+l j)*pair μ i j - l i*B i*cov μ u j - l j*B j*cov μ u i = 0 := by
    rw [← a]
    simp only [pair,cov,mean,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [gen_pair ij]
    ring
  linarith only [e]

theorem Fixed.moments (h : Fixed u μ) (ij : i ≠ j) :
    Moments (moment μ u) (cov μ u i) (cov μ u j) (pair μ i j) :=
  h.pair_eq ij

end
end BollobasScott.RankFour.Full
