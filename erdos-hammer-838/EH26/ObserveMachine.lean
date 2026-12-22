module

public import EH26.ObserveStage

/-! Finite, adaptive ordinary observations. Hidden labels are sampled at
the end. The conditional law at every earlier history is proved below. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


abbrev Trace := List Nat × Point
abbrev State (F : Frame k d) (X : Type) := Posterior F × X

structure Machine (F : Frame k d) (X : Type) where
  turn : (s : State F X) → Stage s.1
  move : State F X → Nat → X

namespace Machine
variable (M : Machine F X)

def step (s : State F X) (a : Nat) : State F X := ((M.turn s).after a,M.move s a)

def follow (s : State F X) : List Nat → State F X
  | [] => s
  | a::l => follow (M.step s a) l

def atTime (s : State F X) (z : Trace) (n : Nat) := M.follow s (z.1.take n)

def cons (a : Nat) (z : Trace) : Trace := (a::z.1,z.2)

def run (s : State F X) : Nat → Law Trace
  | 0 => image (draw s.1) (fun x => ([],x))
  | n+1 => bind (M.turn s).law fun a => image (run (M.step s a) n) (cons a)

theorem fold (s : State F X) (n : Nat) (f : Trace → Rat) :
    (M.run s (n+1)).mean f = (M.turn s).law.mean
      (fun a => (M.run (M.step s a) n).mean fun z => f (cons a z)) := by
  simp only [run,integrals,mean_image]

theorem decomp {s : State F X} {n : Nat} {z : Trace} (hz : Occurs (M.run s (n+1)) z) :
    ∃ a, Occurs (M.turn s).law a ∧ ∃ w, Occurs (M.run (M.step s a) n) w ∧ cons a w = z := by
  simpa only [run,occurs,in_image] using hz

theorem leaf {s : State F X} {z : Trace} (hz : Occurs (M.run s 0) z) :
    z.1 = [] ∧ z.2 ∈ s.1.xs := by
  rw [run,in_image] at hz
  obtain ⟨x,h,rfl⟩ := hz
  exact ⟨rfl,in_draw.mp h⟩

theorem valid {s : State F X} {n : Nat} {z : Trace} (hz : Occurs (M.run s n) z) :
    z.1.length = n ∧ z.2 ∈ s.1.xs := by
  induction n generalizing z s with
  | zero => rw [(M.leaf hz).1]; exact ⟨rfl,(M.leaf hz).2⟩
  | succ n ih =>
    obtain ⟨a,h,w,m,rfl⟩ := M.decomp hz
    obtain ⟨len,p⟩ := ih m
    exact ⟨by simp [cons,len],((M.turn s).range h).1.subset p⟩

theorem label {s : State F X} {n : Nat} {z : Trace} (hz : Occurs (M.run s n) z) (i : Nat) :
    z.2 ∈ (M.atTime s z i).1.xs := by
  induction n generalizing z s i with
  | zero => simp only [atTime,(M.leaf hz).1,List.take_nil,follow]; exact (M.leaf hz).2
  | succ n ih =>
    cases i with
    | zero => exact (M.valid hz).2
    | succ i =>
      obtain ⟨a,h,w,m,rfl⟩ := M.decomp hz
      exact ih m i

theorem answered {s : State F X} {n i : Nat} {z : Trace} (hz : Occurs (M.run s n) z)
    (lt : i < n) : ∃ a, Occurs (M.turn (M.atTime s z i)).law a ∧
      M.atTime s z (i+1) = M.step (M.atTime s z i) a ∧ z.1[i]? = some a := by
  induction n generalizing z s i with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,h,w,m,rfl⟩ := M.decomp hz
    cases i with
    | zero => exact ⟨a,h,rfl,rfl⟩
    | succ i => exact ih (i:=i) (z:=w) m (Nat.lt_of_succ_lt_succ lt)

theorem marginal (s : State F X) (n : Nat) (f : Point → Rat) :
    (M.run s n).mean (fun z => f z.2) = s.1.avg f := by
  induction n generalizing s with
  | zero => rw [run,mean_image,mean_draw]
  | succ n ih =>
    rw [M.fold]
    simp only [cons,ih]
    exact (M.turn s).marginal f

end Machine
end EH26.Observe
