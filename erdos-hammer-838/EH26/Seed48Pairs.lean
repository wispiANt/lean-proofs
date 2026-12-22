module

public import EH26.Det48Exterior
public import EH26.Seed48Frame

/-! Interpret each ordered minor and comparison by the same field
term on both words. The words may overlap arbitrarily. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Det48 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {n : Nat} {e f : Env F}

def Pair (e f : Env F) (x y : F) :=
  ∃ t : Term, t.eval (ops F) e = x ∧ t.eval (ops F) f = y

namespace Pair
variable {x y a b : F}
theorem z : Pair e f 0 0 := ⟨.int 0,Subst.zero,Subst.zero⟩
theorem unit : Pair e f 1 1 := ⟨.int 1,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_one⟩
theorem sg (t : F) (h : t = 1 ∨ t = -1) : Pair e f t t := by
  rcases h with rfl|rfl
  · exact unit
  have u : (ops F).int (-1) = -1 := by
    simp only [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
  exact ⟨.int (-1),u,u⟩

theorem mul (h : Pair e f x y) (k : Pair e f a b) : Pair e f (x*a) (y*b) := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact ⟨.mul t u,rfl,rfl⟩

theorem add (h : Pair e f x y) (k : Pair e f a b) : Pair e f (x+a) (y+b) := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact ⟨.add t u,rfl,rfl⟩

theorem sub (h : Pair e f x y) (k : Pair e f a b) : Pair e f (x-a) (y-b) := by
  rw [show x-a = x + -1*a by grind,show y-b = y + -1*b by grind]
  exact h.add ((sg _ (.inr rfl)).mul k)

theorem scale (h : Pair e f x y) (k : Nat) : Pair e f (k • x) (k • y) := by
  induction k with
  | zero => simp only [Lean.Grind.NatModule.zero_nsmul]; exact z
  | succ k ih => rw [Lean.Grind.NatModule.add_one_nsmul,Lean.Grind.NatModule.add_one_nsmul]; exact ih.add h

theorem lt (h : Pair e f x y) (k : Pair e f a b) (same : Same e f) : x < a ↔ y < b := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := k
  exact same (.less t u)

end Pair

def Paired (e f : Env F) (u v : Col F n) := ∀ i, Pair e f (u i) (v i)

inductive Aligned (e f : Env F) : List (Col F n) → List (Col F n) → Prop
  | nil : Aligned e f [] []
  | cons {u v xs ys} : Paired e f u v → Aligned e f xs ys → Aligned e f (u::xs) (v::ys)

variable {xs ys : List (Col F n)}
theorem wedge_pair (h : Aligned e f xs ys) (i : Fin n) (g k : List (Col F n) → F)
    (hg : ∀ as bs, Aligned e f as bs → Pair e f (g as) (k bs)) :
    Pair e f (wedge (fun x => x i) g xs) (wedge (fun x => x i) k ys) := by
  induction h generalizing g k with
  | nil => exact Pair.z
  | @cons u v as bs a rest ih =>
    rw [wedge,wedge]
    exact ((a i).mul (hg _ _ rest)).sub (ih _ _ (fun s t m => hg _ _ (.cons a m)))

theorem minor_pair (h : Aligned e f xs ys) (rows : List (Fin n)) :
    Pair e f (det rows xs) (det rows ys) := by
  induction rows generalizing xs ys with
  | nil => cases h with
    | nil => exact Pair.unit
    | cons => exact Pair.z
  | cons i rows ih => exact wedge_pair h i _ _ (fun _ _ a => ih a)

theorem join {us vs : List (Col F n)} (h : Aligned e f xs ys) (k : Aligned e f us vs) :
    Aligned e f (xs++us) (ys++vs) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

theorem divide (A B D : List (Col F n)) (h : Aligned e f (A++B) (A++D)) :
    Aligned e f A A ∧ Aligned e f B D := by
  induction A with
  | nil => exact ⟨.nil,h⟩
  | cons a A ih =>
    cases h with
    | cons u k => exact ⟨.cons u (ih k).1,(ih k).2⟩

end EH26.Frame.Seed48
