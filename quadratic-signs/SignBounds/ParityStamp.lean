module
public import SignBounds.ParityBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace QuadraticSigns.Parity
open Finset
variable {n : ℕ}

/-- Place an antipodal assignment on the head using its first sign for orientation. -/
def stamp (ι : Fin 4 ↪ Fin n) (y : Cube 4) (x : Cube n) : Cube n :=
  Function.extend ι (fun i => if x (ι 0) then y i else !(y i)) x

theorem stamp_head (ι : Fin 4 ↪ Fin n) (y : Cube 4) (x : Cube n) (i : Fin 4) :
    stamp ι y x (ι i) = if x (ι 0) then y i else !(y i) := ι.injective.extend_apply _ _ _

def slice (B : Mat n) (ι : Fin 4 ↪ Fin n) (y : Cube 4) (x : Cube n) :=
  centered B (stamp ι y x)

theorem sign_stamp (ι : Fin 4 ↪ Fin n) (y : Cube 4) (x : Cube n) (i : Fin 4) :
    sign (stamp ι y x (ι i)) = sign (y i)*sign (x (ι 0)) := by
  rw [stamp_head]; cases y i <;> cases x (ι 0) <;> norm_num [sign]

theorem stamp_quad (B : Mat n) (ι : Fin 4 ↪ Fin n) (y : Cube 4) :
    Quad (slice B ι y) := by
  apply Quad.subst
  intro i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    exact ⟨ι 0,sign (y j),fun x => sign_stamp ι y x j⟩
  · exact ⟨i,1,fun x => by simp [stamp, Function.extend_apply' _ _ _ h]⟩

def select (ι : Fin 4 ↪ Fin n) (y z : Cube 4) (x : Cube n) : Cube n :=
  if x (ι 0) = x (ι 1) then stamp ι y x else stamp ι z x

theorem select_quad (B : Mat n) (ι : Fin 4 ↪ Fin n) (y z : Cube 4) :
    Quad (fun x => centered B (select ι y z x)) := by
  apply Quad.subst
  intro i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    by_cases h0 : y j = z j
    · refine ⟨ι 0,sign (y j),?_⟩
      intro x
      unfold select; split <;> rw [sign_stamp] ; simp [h0]
    · refine ⟨ι 1,sign (y j),?_⟩
      intro x
      unfold select
      split
      · rename_i he; rw [sign_stamp, he]
      · rename_i hn
        rw [sign_stamp]
        revert h0 hn
        cases y j <;> cases z j <;> cases x (ι 0) <;> cases x (ι 1) <;>
          norm_num [sign] at *
  · refine ⟨i,1,?_⟩
    intro x
    unfold select; split <;> simp [stamp, Function.extend_apply' _ _ _ h]

theorem stamp_flip (ι : Fin 4 ↪ Fin n) (y : Cube 4) (x : Cube n) :
    stamp ι y (flip (ι 1) x) = stamp ι y x := by
  funext i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    simp only [stamp_head, flip, ι.injective.eq_iff]
    norm_num
  · have hi : i ≠ ι 1 := fun e => h ⟨1,e.symm⟩
    simp [stamp, Function.extend_apply' _ _ _ h, flip, hi]

theorem select_avg (B : Mat n) (ι : Fin 4 ↪ Fin n) (y z : Cube 4) (F : ℝ → ℝ) :
    2 * avg (fun x => F (centered B (select ι y z x))) =
      avg (fun x => F (slice B ι y x)) + avg (fun x => F (slice B ι z x)) := by
  let g := fun x => F (centered B (select ι y z x))
  have h (x : Cube n) : g x + g (flip (ι 1) x) =
      F (slice B ι y x) + F (slice B ι z x) := by
    have hh : flip (ι 1) x (ι 0) = x (ι 0) := by simp [flip,ι.injective.eq_iff]
    have hj : flip (ι 1) x (ι 1) = !x (ι 1) := by simp [flip]
    simp only [g, select, hh, hj, stamp_flip, slice]
    by_cases he : x (ι 0) = x (ι 1)
    · simp [he]
    · have he' : x (ι 0) = !x (ι 1) := by
        revert he; cases x (ι 0) <;> cases x (ι 1) <;> decide
      rw [ite_eq_right he, ite_eq_left he', add_comm]
  have ha := congrArg avg (funext h)
  rw [avg_add, avg_flip, avg_add] at ha
  exact (two_mul (avg g)).trans ha

end QuadraticSigns.Parity
