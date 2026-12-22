module

public import EH26.RegisterPrefix
public import EH26.RegisterUniform

/-! Row probabilities at slot boundaries are ratios of products of
conditional cell probabilities, read off the transcript alone. -/

@[expose] public section
namespace EH26.Registers.Process
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X Y : Type}

structure Counted (T : Law X) (ys : List Y) (leaf : Y → X) : Prop where
  positive : 0 < ys.length
  actual : ∀ f : X → Rat, (ys.length:Rat)*T.mean f = total ys (fun y => f (leaf y))

/-- The row names encode precisely the prefix agreement relation.
This formulation allows empty names and different codings for each tree. -/
def Names (ts : List (Test X)) (ys : List Y) (leaf : Y → X) (name : Y → Nat) :=
  ∀ x ∈ ys, ∀ y ∈ ys, name y = name x ↔ agrees ts (leaf x) (leaf y) = true

namespace Counted
variable {T : Law X} {ys : List Y} {leaf : Y → X} (c : Counted T ys leaf)

include c in
theorem occurs {y : Y} (hy : y ∈ ys) : Occurs T (leaf y) := by
  classical
  apply Classical.byContradiction
  intro no
  let f := fun x => if x = leaf y then (1:Rat) else 0
  have eq : T.mean f = T.mean (fun _ => 0) := congr_mean _ (fun x hx =>
    if_neg (by intro e; subst x; contradiction))
  have h := c.actual f
  rw [eq,T.constant,Rat.mul_zero] at h
  have t : 0 < total ys (fun z => f (leaf z)) := freq_p ys leaf y hy
  grind

include c in
theorem frequency {s : List (Test X)} {a : Y → Nat} (code : Names s ys leaf a)
    {x : Y} (hx : x ∈ ys) : freq ys a (a x) = (ys.length:Rat)*block T s (leaf x) := by
  rw [block,c.actual]
  apply total_eq
  intro y hy
  unfold flag
  by_cases e : a y = a x
  · rw [if_pos e,if_pos ((code x hx y hy).mp e)]
  · rw [if_neg e,if_neg (fun h => e ((code x hx y hy).mpr h))]

include c in
theorem conditional {pre mid rest : List (Test X)} {xs : List X} {hp : 0 < xs.length}
    (t : Occurs (compile ((pre++mid)++rest) xs hp).trees T)
    {a b : Y → Nat} (inlet : Names pre ys leaf a) (outlet : Names (pre++mid) ys leaf b)
    {x : Y} (hx : x ∈ ys) :
    prob ys a b x (b x) = odds (pre++mid) xs hp (leaf x) / odds pre xs hp (leaf x) := by
  have u := c.occurs hx
  have q := c.frequency outlet hx
  rw [truncated _ _ _ _ t u] at q
  have p := c.frequency inlet hx
  rw [List.append_assoc] at t
  rw [truncated _ _ _ _ t u] at p
  have refine (y : Y) (hy : y ∈ ys) (h : b y = b x) : a y = a x := by
    have z := (outlet x hx y hy).mp h
    simp only [agrees,List.all_append,Bool.and_eq_true] at z
    exact (inlet x hx y hy).mpr z.1
  have joint : freq ys (pair a b) (a x,b x) = freq ys b (b x) := by
    apply total_eq
    intro y hy
    simp only [pair,Prod.mk.injEq]
    have := refine y hy
    split <;> split <;> grind
  have v := freq_p ys a x hx
  have w : 0 < odds pre xs hp (leaf x) := by
    apply Rat.not_le.mp
    intro e
    have := Rat.mul_le_mul_of_nonneg_left e (Rat.natCast_nonneg (a:=ys.length))
    grind
  apply mul_cancel_p _ v
  rw [prob,Rat.div_mul_cancel (Rat.ne_of_gt v),joint,p,q,
    Rat.mul_comm (ys.length:Rat) (odds pre xs hp (leaf x)),← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt w),Rat.mul_comm]

end Counted
end EH26.Registers.Process
