module

public import RainbowP5.Bounds
public import RainbowP5.Rigidity
public import RainbowP5.Reduction

@[expose] public section
namespace RainbowP5.Incidence
open Lean.Grind Std OrderedRing
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R]

def scale (k : R) (n : Nat) := k * (n : R)
theorem scale_add (k : R) (n m : Nat) :
    scale k (n+m) = scale k n + scale k m := by unfold scale; grind
theorem scale_mul (k : R) (n m : Nat) :
    scale (k^2) (n*m) = scale k n * scale k m := by unfold scale; grind
theorem scale_two (k : R) (n : Nat) :
    scale k (2*n) = 2 * scale k n := by unfold scale; grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem scale_mono {k : R} (hk : 0 ≤ k) {n m : Nat} (h : n ≤ m) :
    scale k n ≤ scale k m := by
  induction h with
  | refl => grind
  | step h ih => rw [Nat.succ_eq_add_one,scale_add]; unfold scale at *; grind

theorem scale_nn {k : R} (hk : 0 ≤ k) (n : Nat) : 0 ≤ scale k n := by
  have := scale_mono hk (Nat.zero_le n)
  unfold scale at *
  grind

variable {V : Type}
def wt (k : R) (l : List V) (t : V → Label) (f : Label → Nat) :=
  scale k (mass l t f)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem weight_add (k : R) (l : List V) (t : V → Label) (f g : Label → Nat) :
    wt k l t (fun x => f x + g x) = wt k l t f + wt k l t g := by
  simp only [wt,mass,tally_add,scale_add]

theorem weight_mono {k : R} (hk : 0 ≤ k) (l : List V) (t : V → Label)
    {f g : Label → Nat} (h : ∀ x, f x ≤ g x) : wt k l t f ≤ wt k l t g :=
  scale_mono hk (tally_le l fun x => h (t x))

theorem sec_scaled {k : R} (hk : 0 ≤ k) (l : List V) (t : V → Label)
    (i : Color) (hi : i ≠ 0) (e : R) (h : 9 ≤ scale (k^2) (capacity l t i) + e) :
    9 + 2 * wt k l t B * wt k l t (m i) + 2 * wt k l t (a i) * wt k l t (u i) ≤
    wt k l t outside ^ 2 + wt k l t (z i) ^ 2 + wt k l t S ^ 2 + e := by
  have hh := secondaryBoundSum l t i hi
  simp only [Nat.mul_assoc, Nat.pow_two] at hh
  have hs := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) hh
  simp only [scale_add,scale_two,scale_mul] at hs
  unfold wt
  grind


theorem stableCounts {k r e : R} (hk : 0 ≤ k) (hr : r^2 = 8)
    (hr' : 2825 ≤ 1000*r) (hr3 : r ≤ 3) (he : 0 ≤ e) (tiny : 1000000*e ≤ 1)
    (l : List V) (t : V → Label) (hn : scale k l.length = 3+r)
    (small : 10 * wt k l t S ≤ 3) (h : ∀ c, 9 ≤ scale (k^2) (capacity l t c)+e) :
    Near r e (wt k l t) := by
  refine near_of_bounds hr hr' hr3 he tiny _ (fun f => scale_nn hk _) (weight_add k l t)
    (fun hh => weight_mono hk l t hh) ?_ small ?_ (fun i hi => sec_scaled hk l t i hi e (h i))
  · simp only [wt,mass,tally_const,Nat.mul_one,hn]
  · have hp := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) (primaryBound l t)
    simp only [Nat.pow_two,scale_add,scale_two,scale_mul] at hp
    have h0 := h 0
    unfold wt
    grind

theorem exact_of_near {r : R} {F : (Label → Nat) → R}
    (nn : 0 ≤ F S) (h : Near r 0 F) :
    F S = 0 ∧ F A = 3 ∧ F (a 1) = 1 ∧ F (a 2) = 1 ∧ F (a 3) = 1 ∧ F B = r := by
  obtain ⟨_,_,_,_,_,ha⟩ := h
  have := ha 1 (by decide)
  have := ha 2 (by decide)
  have := ha 3 (by decide)
  grind

end RainbowP5.Incidence
