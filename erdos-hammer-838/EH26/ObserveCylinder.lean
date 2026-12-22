module

public import EH26.ObserveMachine

/-! Exact disintegration at arbitrary ordinary histories, including
histories of zero probability in the identity without division. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


namespace Machine
variable (M : Machine F X)

def cylinder (l : List Nat) (z : Trace) := bit (z.1.take l.length = l)

def tail (i : Nat) (z : Trace) : Trace := (z.1.drop i,z.2)

theorem prefixLaw (s : State F X) (n : Nat) (l : List Nat) (h : l.length ≤ n)
    (g : Trace → Rat) :
    (M.run s n).mean (fun z => cylinder l z * g (tail l.length z)) =
      (M.run s n).mean (cylinder l) * (M.run (M.follow s l) (n-l.length)).mean g := by
  induction l generalizing n s with
  | nil =>
    have e : cylinder [] = fun _ => 1 := by
      funext z; exact bit_yes rfl
    rw [e,Law.constant,Rat.one_mul]
    simp only [List.length_nil,Nat.sub_zero,follow,tail,List.drop_zero,Rat.one_mul]
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [M.fold,M.fold,← Rat.mul_comm ((M.run _ _).mean g),← Law.scale]
      apply congr_mean
      intro b _
      by_cases e : b = a
      · subst b
        have w (z : Trace) : cylinder (a::l) (cons a z) = cylinder l z := by
          simp [cylinder,cons]
        simp only [w,List.length_cons,follow,Nat.succ_sub_succ_eq_sub]
        rw [Rat.mul_comm]
        exact ih (M.step s a) n (by simpa using h)
      have w (z : Trace) : cylinder (a::l) (cons b z) = 0 := by
        apply bit_no; simp [cons,e]
      simp only [w,Rat.zero_mul,Law.constant,Rat.mul_zero]

theorem posterior (s : State F X) (n : Nat) (l : List Nat) (h : l.length ≤ n)
    (f : Point → Rat) :
    (M.run s n).mean (fun z => cylinder l z * f z.2) =
      (M.run s n).mean (cylinder l) * (M.follow s l).1.avg f := by
  have e := M.prefixLaw s n l h (fun z => f z.2)
  rw [M.marginal] at e
  exact e

theorem one_step (s : State F X) (n : Nat) (l : List Nat) (h : l.length < n)
    (f : Nat → Point → Rat) :
    (M.run s n).mean (fun z => cylinder l z * f ((z.1.drop l.length).headD 0) z.2) =
      (M.run s n).mean (cylinder l) * (M.turn (M.follow s l)).law.mean
        (fun a => ((M.turn (M.follow s l)).after a).avg (f a)) := by
  have e := M.prefixLaw s n l (Nat.le_of_lt h) (fun z => f (z.1.headD 0) z.2)
  rw [show n-l.length = (n-l.length-1)+1 by omega,M.fold] at e
  simp only [cons,List.headD_cons,M.marginal] at e
  exact e

end Machine
end EH26.Observe
