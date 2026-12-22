module

public import EH26.PruningTransfer

/-! A fixed mark list. Each marked atom contributes its mass or its
support indicator. In particular these observables do not see the
number of unmarked children. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

def mass (T : Law X) (x : X) := T.mean fun y => if y = x then 1 else 0
def mark (s : X → Bool) (T : Law X) (x : X) :=
  if s x then mass T x else if Occurs T x then 1 else 0
def marks (s : X → Bool) (zs : List X) (T : Law X) := prod zs (mark s T)
def avg (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (s : X → Bool) (zs : List X) := (compile ts xs h).trees.mean (marks s zs)
def weight (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (s : X → Bool) (zs : List X) := (xs.length:Rat)*avg ts xs h s zs

variable (s : X → Bool) (T : Law X) (x : X) (zs : List X)

theorem mass_absent (m : ¬Occurs T x) : mass T x = 0 := by
  unfold mass
  conv => rhs; rw [← T.constant 0]
  exact congr_mean _ fun y hy => if_neg (fun e : y = x => m (e ▸ hy))

theorem atom_le {p : Rat} (m : (x,p) ∈ T.atoms) : p ≤ mass T x := by
  have r := at_atom m (fun y => if y = x then 1 else 0) (by intro; split <;> decide)
  simpa only [if_true,Rat.mul_one] using! r

theorem range (T : Law X) (x : X) : 0 ≤ mass T x ∧ mass T x ≤ 1 := by
  unfold mass
  constructor
  · conv => lhs; rw [← T.constant 0]
    apply mono; intro; intro; split <;> decide
  · conv => rhs; rw [← T.constant 1]
    apply mono; intro; intro; split <;> decide

theorem mark_le : 0 ≤ mass T x ∧ mass T x ≤ mark s T x ∧ mark s T x ≤ 1 := by
  have r := range T x
  unfold mark
  by_cases m : Occurs T x
  · rw [if_pos m]; split <;> grind
  rw [if_neg m,mass_absent _ _ m]; split <;> grind

theorem absent (m : ¬Occurs T x) : mark s T x = 0 := by
  simp [mark,m,mass_absent T x m]

theorem missing (m : x ∈ zs) (a : ¬Occurs T x) : marks s zs T = 0 := by
  unfold marks
  induction zs with
  | nil => contradiction
  | cons y ys ih =>
    rw [prod]
    rcases List.mem_cons.mp m with rfl|b
    · rw [absent _ _ _ a,Rat.zero_mul]
    · rw [ih b,Rat.mul_zero]

theorem nn : 0 ≤ marks s zs T := by
  unfold marks
  induction zs with
  | nil => exact (by decide : (0:Rat) ≤ 1)
  | cons y ys ih => exact Rat.mul_nonneg (Rat.le_trans (mark_le s T y).1 (mark_le s T y).2.1) ih

theorem avg_nn (ts : List (Test X)) (xs : List X) (p : 0 < xs.length) :
    0 ≤ avg ts xs p s zs := by
  unfold avg
  conv => lhs; rw [← (compile ts xs p).trees.constant 0]
  exact mono _ fun T _ => nn s T zs

theorem wnn (ts : List (Test X)) (xs : List X) (p : 0 < xs.length) :
    0 ≤ weight ts xs p s zs := Rat.mul_nonneg Rat.natCast_nonneg (avg_nn ..)

theorem single (ts : List (Test X)) (xs : List X) (p : 0 < xs.length) :
    weight ts xs p (fun _ => true) [x] = total xs (fun y => if y = x then 1 else 0) := by
  unfold weight avg marks
  simp only [prod,mark,if_true,mass,Rat.mul_one,Process.marginal,compiled,
    empirical_mean,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),
    Rat.one_mul]

theorem weak (ts : List (Test X)) (xs : List X) (p : 0 < xs.length) :
    weight ts xs p (fun _ => true) [x] ≤ weight ts xs p s [x] := by
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply mono
  intro M _
  simp only [marks,prod,Rat.mul_one]
  exact (mark_le s M x).2.1

theorem split_prod (p : X → Bool) (f : X → Rat) :
    prod zs f = prod (zs.filter p) f * prod (zs.filter fun x => !p x) f := by
  induction zs with
  | nil => simp [prod]
  | cons y ys ih => cases e : p y <;> simp [prod,e,ih] <;> grind

def fee (s : X → Bool) (zs : List X) (p : Rat) := prod zs fun x => if s x then p else 1

theorem mix_marks (L R : Law X) (c : Coin) (p : X → Bool)
    (a : ∀ x, Occurs L x → p x = true) (b : ∀ x, Occurs R x → p x = false) :
    marks s zs (c.mix L R) =
      fee s (zs.filter p) c.p * marks s (zs.filter p) L *
      (fee s (zs.filter fun x => !p x) c.q * marks s (zs.filter fun x => !p x) R) := by
  unfold marks fee
  rw [split_prod zs p,← prod_mul,← prod_mul]
  congr 1
  · apply prod_eq
    intro y hy
    have m : ¬Occurs R y := by have := (List.mem_filter.mp hy).2; grind
    have e : mass (c.mix L R) y = c.p * mass L y := by
      unfold mass; rw [Coin.mix_mean]; change _ + c.q * mass R y = _
      rw [mass_absent _ _ m,Rat.mul_zero,Rat.add_zero]
    simp [mark,e,Coin.mix_occurs,m]; split <;> simp_all
  · apply prod_eq
    intro y hy
    have m : ¬Occurs L y := by have := (List.mem_filter.mp hy).2; grind
    have e : mass (c.mix L R) y = c.q * mass R y := by
      unfold mass; rw [Coin.mix_mean]; change c.p * mass L y + _ = _
      rw [mass_absent _ _ m,Rat.mul_zero,Rat.zero_add]
    simp [mark,e,Coin.mix_occurs,m]; split <;> simp_all

end EH26.Later
