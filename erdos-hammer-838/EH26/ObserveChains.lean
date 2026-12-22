module

public import EH26.ObserveBook

/-! A balanced family of strict chains specifies the auxiliary draw.
Conditional on the draw, the law of the cell is exactly its width. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

variable {i t : Nat}

structure Chains (P : Posterior F) (t i : Nat) where
  grid : 0 < t
  active : i < F.q
  law : Law Nat
  cells : Nat → List Cell
  order : ∀ j, Occurs law j → (cells j).Pairwise Strict
  u : Cell → Rat
  intervals : Intervals P.xs (P.Cross t i) (fun x => u (P.square t i x))
  balanced : ∀ c, P.avg (fun x => bit (P.square t i x = c)) =
    u c * chance law (fun j => c ∈ cells j)

namespace Chains
variable (A : Chains P t i)

def draws (c : Cell) := given A.law (fun j => c ∈ A.cells j)

theorem possible {x} (hx : x ∈ P.xs) :
    0 < chance A.law (fun j => P.square t i x ∈ A.cells j) := by
  have h : P.μ x ≤ P.avg (fun y => bit (P.square t i y = P.square t i x)) := by
    rw [← P.diagonal hx]
    apply P.mono
    intro y _
    by_cases e : x = y
    · rw [e,bit_yes rfl,bit_yes rfl]; exact Rat.le_refl
    rw [bit_no e]; exact bit_nn _
  rw [A.balanced] at h
  have p := P.pos x hx
  have q := A.intervals.pos _ hx
  apply Rat.not_le.mp
  intro e
  have := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt q)
  grind

theorem joint (c : Cell) (f : Nat → Rat) (hx : ∃ x ∈ P.xs, P.square t i x = c) :
    P.avg (fun x => bit (P.square t i x = c)) * (A.draws c).mean f =
      A.law.mean (fun j => A.u c * (bit (c ∈ A.cells j)*f j)) := by
  obtain ⟨x,m,rfl⟩ := hx
  rw [A.balanced,Rat.mul_assoc,draws,conditional (A.possible m),Law.scale]

theorem either {c z : Cell} {l : List Cell} (order : l.Pairwise Strict)
    (m : c ∈ l) (n : z ∈ l) : c = z ∨ Strict c z ∨ Strict z c := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨r,s⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp m with rfl|p <;> rcases List.mem_cons.mp n with rfl|q
    · exact .inl rfl
    · exact .inr (.inl (r _ q))
    · exact .inr (.inr (r _ p))
    exact ih s p q

def cellNum {t : Nat} (c : Cell) := (t+1)*c.1 + c.2

theorem increasing {x y} (ht : 0 < t) (hx : x ∈ P.xs)
    (h : Strict (P.square t i x) (P.square t i y)) :
    cellNum (t:=t) (P.square t i x) < cellNum (t:=t) (P.square t i y) := by
  have u := Nat.mul_le_mul_left (t+1) (Nat.succ_le_of_lt h.1)
  have v : (P.square t i x).2 < t := (P.range hx ht _).1
  unfold cellNum
  rw [Nat.mul_succ] at u
  omega

theorem cross {x y j} (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (a : Occurs (A.draws (P.square t i x)) j) (b : Occurs (A.draws (P.square t i y)) j)
    (h : cellNum (t:=t) (P.square t i x) < cellNum (t:=t) (P.square t i y)) :
    x.x < y.x ∧ F.edge x y = i := by
  obtain ⟨m,c⟩ := in_given (A.possible hx) a
  obtain ⟨_,z⟩ := in_given (A.possible hy) b
  rcases either (A.order _ m) c z with e|e|e
  · rw [e] at h; omega
  · exact (P.lift A.grid hx hy e).1
  have := increasing A.grid hy e
  omega

end Chains
end EH26.Observe
