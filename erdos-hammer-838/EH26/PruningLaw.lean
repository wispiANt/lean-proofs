module

public import EH26.PruningVector

/-! A rational law of a tree and a distinguished leaf, with an
explicit posterior on a finite observation. At null observations the
default distribution is irrelevant. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Registers EH25.Geo
open Geo.Words.Game.Marker
open scoped Classical
variable {X Y : Type}

def atoms (L : Law X) : Dist (X × Rat) where
  atoms := L.atoms
  prob := Prod.snd
  nonneg _ h := Rat.le_of_lt (L.positive _ h)
  unit := normal _

def convert (L : Law X) := Cells.Mixture.combine (atoms L) fun x => Cells.pointMass x.1

theorem convert_mean (L : Law X) (f : X → Rat) : (convert L).mean f = L.mean f := by
  rw [convert,Cells.Mixture.mean]
  simp only [Cells.point_mean]
  simp only [Dist.mean,atoms,Law.mean,sum_total]

def pairLaw (L : Law (Law X)) :=
  Cells.Mixture.combine (convert L) fun T =>
    Cells.Mixture.combine (convert T) fun x => Cells.pointMass (T,x)

theorem joint (L : Law (Law X)) (f : Law X → X → Rat) :
    (pairLaw L).mean (fun z => f z.1 z.2) = L.mean (fun T => T.mean (f T)) := by
  simp only [pairLaw,Cells.Mixture.mean,Cells.point_mean,convert_mean]

def mask (D : Dist X) (q : X → Y) (a : Y) (x : X) := if q x = a then D.prob x else 0

def mass (D : Dist X) (q : X → Y) (a : Y) := total D.atoms (mask D q a)

theorem nonnegative (D : Dist X) (q : X → Y) (a : Y) {x : X} (h : x ∈ D.atoms) :
    0 ≤ mask D q a x := by
  rw [mask]
  split
  · exact D.nonneg _ h
  exact Rat.le_refl

def conditioned (D : Dist X) (q : X → Y) (a : Y) : Dist X :=
  if h : 0 < mass D q a then
    ⟨D.atoms, fun x => (mass D q a)⁻¹ * mask D q a x,
     fun _ hx => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr h)) (nonnegative D q a hx),
     by rw [total_mul]; exact Rat.inv_mul_cancel _ (Rat.ne_of_gt h)⟩
  else D

theorem conditional_mean (D : Dist X) (q : X → Y) (a : Y) (f : X → Rat) :
    mass D q a * (conditioned D q a).mean f =
      D.mean (fun x => if q x = a then f x else 0) := by
  have e : D.mean (fun x => if q x = a then f x else 0) =
      total D.atoms (fun x => mask D q a x * f x) := by
    apply total_eq
    intro x _
    unfold mask
    by_cases h : q x = a <;> simp [h]
  rw [e,conditioned]
  split
  · rename_i p
    simp only [Dist.mean,Rat.mul_assoc,total_mul]
    rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.one_mul]
  rename_i p
  have z := Rat.le_antisymm (Rat.not_lt.mp p)
    (show 0 ≤ mass D q a from total_nonneg _ _ fun _ hx => nonnegative D q a hx)
  rw [z,Rat.zero_mul,← Rat.mul_zero (D.atoms.length:Rat),← total_const]
  apply total_eq
  intro x hx
  have b : mask D q a x ≤ mass D q a :=
    Cutting.item_le (w:=mask D q a) (fun _ h => nonnegative D q a h) hx
  rw [z] at b
  rw [Rat.le_antisymm b (nonnegative D q a hx),Rat.zero_mul]

end EH26.Packets
