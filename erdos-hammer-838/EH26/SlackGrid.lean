module

public import EH26.SlackChains

/-! Midpoint bins are stable under convergent perturbations
away from the finitely many grid boundaries. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


def Interior (P : Posterior F) (t i : Nat) :=
  ∀ x ∈ P.xs, ∀ r, r = i ∨ r = i+1 → 2*(P.bin t r x:Rat) < (t:Rat)*P.rank r x

def Coordinate (F : Frame k d) (xs : List Point) (f : Point → Rat) (t r : Nat) (x : Point) :=
  (t:Rat)*total xs (fun z => f z * Posterior.score F r x z)

def Inside (P : Posterior F) (f : Point → Rat) (t i : Nat) :=
  ∀ x ∈ P.xs, ∀ r, r = i ∨ r = i+1 →
    2*(P.bin t r x:Rat) < Coordinate F P.xs f t r x ∧
    Coordinate F P.xs f t r x < 2*((P.bin t r x:Rat)+1)

theorem inside {f : Nat → Point → Rat} (ht : 0 < t) (h : Interior P t i)
    (a : ∀ x ∈ P.xs, Approaches (fun n => f n x) (R.rat (P.μ x))) :
    Eventually fun n => Inside P (f n) t i := by
  have bound (x) (hx : x ∈ P.xs) (r) (hr : r = i ∨ r = i+1) :
      Eventually fun n =>
        2*(P.bin t r x:Rat) < Coordinate F P.xs (f n) t r x ∧
        Coordinate F P.xs (f n) t r x < 2*((P.bin t r x:Rat)+1) := by
    have u : Approaches (fun n => Coordinate F P.xs (f n) t r x) (R.rat ((t:Rat)*P.rank r x)) := by
      rw [← R.mul_rat]
      apply (Approaches.fixed _).mul
      apply Approaches.sumRat (f:=fun n z => f n z * Posterior.score F r x z)
        (g:=fun z => P.μ z * Posterior.score F r x z)
      intro y hy
      rw [← R.mul_rat]
      exact (a _ hy).mul (Approaches.fixed _)
    exact (u.lt_rat (h x hx r hr)).and (u.rat_lt (P.range hx ht r).2.2)
  apply Geo.RealPlane.finite P.xs
  intro x hx
  apply ((bound x hx i (.inl rfl)).and (bound x hx (i+1) (.inr rfl))).mono
  intro n b r hr
  rcases hr with rfl|rfl
  · exact b.1
  exact b.2

theorem bin_unique {a b : Nat} {x : Rat} (l : 2*(a:Rat) ≤ x)
    (u : x < 2*((b:Rat)+1)) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro e
  have c := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt e)
  rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at c
  grind

theorem Inside.same (h : Inside P Q.μ t i) (ht : 0 < t) (e : Q.xs = P.xs)
    {x} (hx : x ∈ P.xs) : Q.square t i x = P.square t i x := by
  have b (r) (hr : r = i ∨ r = i+1) : Q.bin t r x = P.bin t r x := by
    obtain ⟨_,l,u⟩ := Q.range (show x ∈ Q.xs by rwa [e]) ht r
    obtain ⟨c,d⟩ := h x hx r hr
    rw [Coordinate,← e] at c d
    exact Nat.le_antisymm (bin_unique l d) (bin_unique (Rat.le_of_lt c) u)
  exact Prod.ext (b i (.inl rfl)) (b (i+1) (.inr rfl))

end EH26.Slack
