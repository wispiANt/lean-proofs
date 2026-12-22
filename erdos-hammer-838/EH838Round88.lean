module

public import EH26.Lower85.Final
public import EH838Round87.Estimate
public import EH838Round87.Upper120.Schedule

/-! Upper bounds from the 120-stage graph, the resulting interval for the
coefficient, and the program that approximates it. -/

@[expose] public section
namespace EH838Upper120

/-- The original 120-stage graph, with no change of multiplicities. -/
theorem baseline :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat (459833/1000000) := by
  have h := Half.Graph.coefficient_of_graph cert checked top
  rwa [show ((cert.yn:Rat)/cert.yd) = 459833/1000000 by decide +kernel] at h

/-- The same components with new integer multiplicities. -/
theorem reweighted :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat bound :=
  EH838Upper.Portfolio.reprice cert checked 120 weights rate num den admissible
    (by decide +kernel) (by decide +kernel) wins120

end EH838Upper120

namespace EH26.Joint
open Sweep.Scalar.Field.Uni EH838Upper120

theorem coefficient_upper88 : coefficient ≤ R.rat Schedule.bound :=
  EH838Upper.Sparse.certify cert checked Schedule.horizon Schedule.parts
    Schedule.rate Schedule.num Schedule.den Schedule.valid
    (by decide +kernel) (by decide +kernel) Schedule.fits

end EH26.Joint

namespace EH838.Round88
open EH26 EH26.Plane83 EH26.Sweep.Scalar.Field.Uni
open EH26.ComputeMachine EH26.Tail

def interval : Enclosure where
  lo := 3/8
  hi := EH838Upper120.Schedule.bound
  lower := Connect.coefficient_lower_three_eighths
  upper := Joint.coefficient_upper88

/-- The endpoints and the displayed decimal approximation as exact rationals. -/
theorem measured :
    interval.lo = 375000/1000000 ∧ interval.hi = 45373338733412/100000000000000 ∧
    interval.mid = 41436669366706/100000000000000 ∧ interval.radius = 3936669366706/100000000000000 := by
  decide +kernel

theorem radius_lt : interval.radius < 1/25 := by decide +kernel

theorem first_five : interval.Covers 5 := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Request a strict error below 2⁻ᵏ. A failed budget returns none.
Requests through k = 4 require no search at all. -/
def estimate := interval.estimate 5

theorem zero_budget {k : Nat} (h : k ≤ 4) : estimate k 0 = some interval.mid :=
  interval.immediate (by omega) 0

theorem estimate_correct {k fuel : Nat} {z : Rat} (h : estimate k fuel = some z) :
    R.rat z - R.rat (unitAt k) < Joint.coefficient ∧
    Joint.coefficient < R.rat z + R.rat (unitAt k) :=
  interval.accurate first_five h

theorem sufficient_budget (k : Nat) : ∃ fuel z, estimate k fuel = some z :=
  interval.answers 5 k

/-- The full estimator eventually answers the absolute error .001 request.
This theorem supplies neither a practical budget nor the numerical answer. -/
theorem one_thousandth_eventually : ∃ fuel z, estimate 10 fuel = some z ∧
    R.rat (z - 1/1000) < Joint.coefficient ∧ Joint.coefficient < R.rat (z + 1/1000) := by
  obtain ⟨fuel,z,h⟩ := sufficient_budget 10
  have a := estimate_correct h
  rw [R.sub_rat, R.add_rat] at a
  have u : unitAt 10 < 1/1000 := by decide +kernel
  exact ⟨fuel,z,h,Std.lt_of_le_of_lt ((Joint.le_rat _ _).mpr (by grind)) a.1,
    Std.lt_of_lt_of_le a.2 ((Joint.le_rat _ _).mpr (by grind))⟩

/-- F counts all convex subsets in the worst planar configuration of n
distinct points in general position. L is log base two on positive integers.
The explicit program tries the finite enclosure first. -/
theorem limit_computable_interval : ∃ c : R,
    (∀ (F : Nat → Nat) (L : Nat → R), (∀ n, Least n (F n)) → IsLog2 L →
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N,
        c - ε < L (F n) / (L n)^2 ∧ L (F n) / (L n)^2 < c + ε) ∧
    (∃ f : Nat → Rat, Computable f ∧ (∀ k, Eval (interval.program 5) k (Data.code (f k))) ∧
      (∀ k ≤ 4, f k = interval.mid) ∧
      ∀ k, R.rat (f k) - R.rat (1/((2^k:Nat):Rat)) < c ∧
        c < R.rat (f k) + R.rat (1/((2^k:Nat):Rat))) ∧
    R.rat (3/8) ≤ c ∧ c ≤ R.rat EH838Upper120.Schedule.bound ∧
    R.rat interval.mid - R.rat interval.radius ≤ c ∧
    c ≤ R.rat interval.mid + R.rat interval.radius := by
  obtain ⟨f,ev,fast,acc⟩ := interval.computes first_five
  refine ⟨Joint.coefficient, ?_, ⟨f,⟨_,ev⟩,ev,fun k h => fast k (by omega),acc⟩,
    interval.lower,interval.upper,interval.encloses⟩
  intro F L hF hL ε p
  obtain ⟨N,h⟩ := Round34.original ε p
  refine ⟨max N 1,fun n hn => ?_⟩
  have e : F n = Original.includingEmpty n := (least_iff n (F n)).mp (hF n)
  have pos : 0 < Original.includingEmpty n := Nat.succ_pos _
  rw [e,log_unique hL pos,log_unique hL (show 0 < n by omega)]
  exact h n (by omega)

end EH838.Round88
