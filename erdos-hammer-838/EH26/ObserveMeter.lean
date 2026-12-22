module

public import EH26.ObserveMachine
public import EH26.ObservePolicy

/-! Counting on generated trajectories, including side questions. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

namespace Machine
variable (M : Machine F X)

def meter (s : State F X) (f : State F X → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => f s + (M.turn s).law.mean fun a => meter (M.step s a) f n

def tally (s : State F X) (f : State F X → Rat) (z : Trace) :=
  total (List.range z.1.length) (fun i => f (M.atTime s z i))

theorem measured (s : State F X) (f : State F X → Rat) (n : Nat) :
    (M.run s n).mean (M.tally s f) = M.meter s f n := by
  induction n generalizing s with
  | zero =>
    rw [meter,← (M.run s 0).constant 0]
    apply congr_mean
    intro z hz
    rw [tally,(M.valid hz).1,List.range_zero,total]
  | succ n ih =>
    rw [M.fold,meter]
    have a : ∀ j z, M.tally s f (cons j z) = f s + M.tally (M.step s j) f z := by
      intro j z
      simp only [tally,cons,List.length_cons,List.range_succ_eq_map,total,mapped]
      rfl
    simp only [a,Law.add,Law.constant,ih]

theorem debit (s : State F X) (n : Nat) (f u : State F X → Rat) (p : Rat)
    (nn : ∀ b, 0 ≤ u b) (paid : ∀ b, p*f b +
      (M.turn b).law.mean (fun j => u (M.step b j)) ≤ u b) :
    p*M.meter s f n ≤ u s := by
  induction n generalizing s with
  | zero => rw [meter,Rat.mul_zero]; exact nn _
  | succ n ih =>
    rw [meter,Rat.mul_add,← Law.scale]
    have h := mono (M.turn s).law (f:=fun a => p*M.meter (M.step s a) f n)
      (g:=fun a => u (M.step s a)) (fun a _ => ih _)
    have := paid s
    grind

theorem meter_add (s : State F X) (f g : State F X → Rat) (n : Nat) :
    M.meter s (fun b => f b+g b) n = M.meter s f n + M.meter s g n := by
  induction n generalizing s with
  | zero => rw [meter,meter,meter,Rat.add_zero]
  | succ n ih => simp only [meter,ih,Law.add]; grind

theorem meter_scale (s : State F X) (p : Rat) (f : State F X → Rat) (n : Nat) :
    M.meter s (fun b => p*f b) n = p*M.meter s f n := by
  induction n generalizing s with
  | zero => rw [meter,meter,Rat.mul_zero]
  | succ n ih => simp only [meter,ih,Law.scale,Rat.mul_add]

theorem meter_le (s : State F X) (f g : State F X → Rat) (n : Nat)
    (h : ∀ b, f b ≤ g b) : M.meter s f n ≤ M.meter s g n := by
  induction n generalizing s with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [meter,meter]
    have a := mono (M.turn s).law (f:=fun j => M.meter (M.step s j) f n)
      (g:=fun j => M.meter (M.step s j) g n) (fun _ _ => ih _)
    have := h s
    grind

end Machine
end EH26.Observe
