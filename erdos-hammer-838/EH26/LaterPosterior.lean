module

public import EH26.LaterPrefix

/-! Use the segment ending at the current entrance. The screen
tests its word on every erased binary prefix. All needed register
indices at an earlier split are functions of that word. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

open Cells.Scale (dyad pos pay)
open Geo.Words.Game.Marker (precision)

variable {n : Nat} {xs : List X} {P : X → Prop} {u : X → Nat}
    {pa pb ts us : List (Test X)}

def Paid (xs : List X) (P : X → Prop) (us : List (Test X)) (u : X → Nat) (n : Nat) :=
  ∀ x ∈ xs, P x → ∀ f ∈ prefixes xs us, Geo.Words.Game.Marker.precision n ≤ prob xs f u x (u x)

theorem price (h : Paid xs P (pb++us) u n)
    (e : ∀ x ∈ xs, ∀ y ∈ xs, Process.agrees pb x y = true → u y = u x →
      Process.agrees pa x y = true) (x : X) (m : x ∈ xs) (ok : P x) :
    ((pool pb xs x).length:Rat) ≤ dyad n * (pool pa xs x).length := by
  let f := transcript xs pb
  have p := h x m ok f (listed xs pb us)
  have a := freq_p xs f x m
  have b := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt a)
  rw [prob,Rat.div_mul_cancel (Rat.ne_of_gt a)] at b
  have c : freq xs (pair f u) (pair f u x) ≤ freq xs (transcript xs pa) (transcript xs pa x) := by
    apply total_le
    intro y hy
    simp only [pair,Prod.mk.injEq,f,transcript_eq m hy]
    split
    · rename_i d
      rw [if_pos (e _ m _ hy d.1 d.2)]
      exact Rat.le_refl
    split <;> decide
  have r := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans b c) (Rat.le_of_lt (pos n))
  rw [← Rat.mul_assoc,pay,Rat.one_mul] at r
  rw [count_pool pb xs x f (fun y hy => (transcript_eq m hy pb).symm),
    count_pool pa xs x (transcript xs pa) (fun y hy => (transcript_eq m hy pa).symm)]
  exact r

variable (A B : Script X)
structure Interlock (A B : Script X) (u : X → Nat) (ls : List Nat) : Prop where
  population : B.xs = A.xs
  splits : ∀ j, B.split j = A.split j
  gate : ∀ x ∈ A.xs, ∀ y ∈ A.xs, A.gate y = A.gate x → B.gate y = B.gate x
  refine : ∀ j, ∀ x ∈ A.xs, ∀ y ∈ A.xs, A.key j y = A.key j x → B.key j y = B.key j x
  recover : ∀ j ∈ ls, ∀ x ∈ A.xs, ∀ y ∈ A.xs, B.key j y = B.key j x → u y = u x →
    A.key j y = A.key j x

theorem plain (xs : List X) (v : X → Nat) (b : Bool) :
    ∀ t ∈ tests xs b v, t.branch = b := by
  intro t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem inlet {ls rs : List Nat} {i : Nat} (e : A.times = ls++i::rs)
    (q : B.times = ls++i::rs) (b : B.xs = A.xs)
    (r : ∀ x ∈ A.xs, ∀ y ∈ A.xs, A.key i y = A.key i x → B.key i y = B.key i x) :
    Refines A.xs (A.pre ls ++ A.ask i) (B.pre ls ++ B.ask i) := by
  intro x hx y hy h
  exact (B.inlet q (b.symm ▸ hx) (b.symm ▸ hy)).mpr (r x hx y hy ((A.inlet e hx hy).mp h))

end EH26.Later
