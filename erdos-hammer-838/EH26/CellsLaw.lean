module

public import EH26.CellsEligible

/-! Finite mixture, including repeated outcomes with different masses,
for the marker simulation. No decidable equality of real archives is
needed at runtime because these laws are only used existentially. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker Erdos838.Core EH25.Geo
open scoped Classical

variable {A B : Type}

def uniform (l : List A) (h : 0 < l.length) : Dist A where
  atoms := l
  prob _ := (l.length:Rat)⁻¹
  nonneg _ _ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr h))
  unit := by rw [total_const,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]

theorem uniform_lower {l : List A} (h : 0 < l.length) (a : A) :
    1 ≤ (l.length:Rat)*(uniform l h).prob a :=
  by change 1 ≤ (l.length:Rat)*(l.length:Rat)⁻¹; rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]; exact Rat.le_refl

def pointMass (a : A) : Dist A where
  atoms := [a]
  prob _ := 1
  nonneg _ _ := by decide
  unit := by simp [total,Rat.add_zero]

theorem point_mean (a : A) (f : A → Rat) : (pointMass a).mean f = f a := by
  simp [Dist.mean,pointMass,total,Rat.add_zero]

theorem mean_congr (L : Dist A) {f g : A → Rat} (h : ∀ x ∈ L.atoms, f x = g x) :
    L.mean f = L.mean g := total_eq _ _ _ (fun x hx => by rw [h _ hx])

private theorem delta (l : List A) (nd : l.Nodup) {x : A} (hx : x ∈ l) (f : A → Rat) :
    total l (fun y => f y * flagOf (x = y)) = f x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨p,n⟩ := List.nodup_cons.mp nd
    rw [total]
    rcases List.mem_cons.mp hx with rfl|h
    · have e := total_eq l (fun z => f z * flagOf (x = z)) (fun _ => 0)
        (fun z hz => by have e : x ≠ z := fun eq => p (eq.symm ▸ hz); simp [flagOf,e,Rat.mul_zero])
      rw [e,total_const,flag_hit rfl]; grind
    · have ne : x ≠ y := fun eq => p (eq ▸ h)
      rw [flagOf,if_neg ne,ih n h]; grind

namespace Mixture
variable (L : Dist A) (K : A → Dist B)

def support := Render.unique (L.atoms.flatMap (fun a => (K a).atoms))
def weight (y : B) := L.mean (fun a => (K a).mean fun b => flagOf (b = y))

theorem integrates (f : B → Rat) :
    total (support L K) (fun y => weight L K y * f y) = L.mean (fun a => (K a).mean f) := by
  have rewrite (y : B) : weight L K y * f y =
      L.mean (fun a => (K a).mean (fun b => f y * flagOf (b = y))) := by
    simp only [Dist.scale,weight]; grind
  simp only [rewrite,← Dist.sum]
  apply mean_congr
  intro a ha
  apply mean_congr
  intro b hb
  exact delta _ (Render.distinct _).1 ((Render.distinct _).2 b |>.mpr
    (List.mem_flatMap.mpr ⟨_,ha,hb⟩)) _

def combine : Dist B where
  atoms := support L K
  prob := weight L K
  nonneg _ _ := L.nn (fun a _ => (K a).nn (fun _ _ => flag_nn _))
  unit := by simpa only [Rat.mul_one,Dist.constant] using integrates L K (fun _ => 1)

theorem mean (f : B → Rat) :
    (combine L K).mean f = L.mean (fun a => (K a).mean f) := integrates L K f

end Mixture

end EH26.Cells
