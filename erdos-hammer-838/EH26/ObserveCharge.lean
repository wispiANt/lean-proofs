module

public import EH26.ObserveAverage
public import EH26.ObserveStage

/-! Calibration at a single observation. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Laws (atom)
variable {t i : Nat}

namespace Stage

def price (S : Stage P) (r : Nat) (x : Point) := if r = S.active then S.C.width x else 1

def Proper (S : Stage P) := ∀ r x, x ∈ P.xs → ∀ j, Occurs (S.aux r x) j →
    P.avg (fun y => if S.cell r y = S.cell r x then atom (S.aux r y) j else 0) =
      S.price r x * P.avg (fun y => atom (S.aux r y) j)

theorem ordinary (P : Posterior F) (f : Point → X) : (plain P f).Proper := by
  intro r x _ j _
  simp only [plain,price,ask,ite_self,if_true,Rat.one_mul]
  erw [ite_self,Rat.one_mul]

private theorem selected {x} (A : Dense P t i) (hx : x ∈ P.xs) (j : Nat)
    (hj : Occurs (A.draws (P.square t i x)) j) :
    P.avg (fun y => if Chains.cellNum (t:=t) (P.square t i y) =
        Chains.cellNum (t:=t) (P.square t i x)
      then atom (A.draws (P.square t i y)) j else 0) =
      A.u (P.square t i x) * P.avg (fun y => atom (A.draws (P.square t i y)) j) := by
  let f := fun k : Nat => if k = j then (1:Rat) else 0
  have eq : P.avg (fun y => if Chains.cellNum (t:=t) (P.square t i y) =
        Chains.cellNum (t:=t) (P.square t i x)
      then atom (A.draws (P.square t i y)) j else 0) =
      P.avg (fun y => bit (P.square t i y = P.square t i x) *
        (A.draws (P.square t i x)).mean f) := by
    apply total_eq
    intro y hy
    dsimp only [atom]
    split
    · rename_i e
      rw [square_eq A.grid hy hx e,bit_yes rfl,Rat.one_mul]
    · rename_i e
      have q : P.square t i y ≠ P.square t i x := fun h => e (by rw [h])
      rw [bit_no q,Rat.zero_mul]
  rw [eq,P.scaleR,A.joint _ f ⟨_,hx,rfl⟩]
  unfold atom
  rw [A.mixture f (by intro; unfold f; split <;> decide)
    (by intro; unfold f; split <;> decide),← Law.scale]
  apply congr_mean
  intro k _
  by_cases e : k = j
  · subst k
    rw [bit_yes (in_given (A.possible hx) hj).2,Rat.one_mul]
  simp [f,e]

theorem active_charge (A : Dense P t i) : (observe A).Proper := by
  intro r x hx j h
  by_cases e : r = i
  · subst r
    simp only [observe,price,if_true] at h ⊢
    exact selected A hx j h
  simp [observe,price,e]

end Stage
end EH26.Observe
