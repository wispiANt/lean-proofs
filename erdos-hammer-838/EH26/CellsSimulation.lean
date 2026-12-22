module

public import EH26.CellsLaw

/-! A bounded uniform draw among earlier cell vectors and among menu
entries. Excess-count branches can be assigned the dummy reading. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker

variable {C : Calendar} {k G m N : Nat} {B W E : Type}

structure Sampler (B W E : Type) (N : Nat) where
  bands : Dist B
  vectors : B → List W
  positive : ∀ b, 0 < (vectors b).length
  length : ∀ b ∈ bands.atoms, (vectors b).length ≤ N
  histories : B → W → Dist E
  pool : B → W → E → Pool
  enabled : B → Bool

namespace Sampler
variable (D : Menu C k G m) (A : Sampler B W E N)

def vectorLaw (b : B) := uniform (A.vectors b) (A.positive b)

def entry (D : Menu C k G m) : Dist (Rule C k G) :=
  uniform D.rules (List.length_pos_of_mem D.dummy)

def record (b : B) (w : W) (e : E) (r : Rule C k G) :=
  if A.enabled b then r (A.pool b w e) else (none,blank)

def law := Mixture.combine A.bands fun b =>
  Mixture.combine (A.vectorLaw b) fun w =>
    Mixture.combine (A.histories b w) fun e =>
      Mixture.combine (entry D) fun r => pointMass (A.record b w e r)

theorem law_mean (f : Packet C k G → Rat) :
    (A.law D).mean f = A.bands.mean (fun b => (A.vectorLaw b).mean fun w =>
      (A.histories b w).mean fun e => (entry D).mean fun r => f (A.record b w e r)) := by
  simp only [law,Mixture.mean,point_mean]

def menu (T : Tower) (s : Nat) (b : B) (w : W) (e : E) :=
  if A.enabled b then D.predicates T s (A.pool b w e) else []

def simulation {s : Nat} {T : Tower}
    {J : Design (Packet C k G) (T.system G) s} (lawful : J.law = A.law D)
    (exactTest : J.test = test T s) :
    Simulation B W E (Rule C k G) J N D.rules.length where
  bands := A.bands
  cells := A.vectorLaw
  history := A.histories
  entry _ _ _ := entry D
  record := A.record
  menu := A.menu D T s
  represents b _ w _ e _ f hf := by
    unfold menu at hf
    split at hf
    · next h =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact ⟨r,hr,by rw [record,if_pos h,exactTest]⟩
    · contradiction
  vectors b hb w hw := by
    exact Rat.le_trans (uniform_lower (A.positive b) w)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (A.length b hb))
        ((A.vectorLaw b).nonneg _ hw))
  indices _ _ _ _ _ _ r _ := uniform_lower (List.length_pos_of_mem D.dummy) r
  law f := by rw [lawful,A.law_mean D]

end Sampler
end EH26.Cells
