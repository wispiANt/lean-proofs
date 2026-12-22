module

public import EH838Round87.Shortcut
public import EH26.Plane83

/-!
A certified enclosure gives a constant-time midpoint for coarse precisions.
The complete program is still available for all finer requests. Both
branches refer to the same coefficient of the original planar problem.
-/

@[expose] public section
namespace EH838
open EH26 EH26.Sweep.Scalar.Field.Uni EH26.Tail
open EH26.ComputeMachine EH26.ComputeSearch

/-- The proof fields disappear at runtime. -/
structure Enclosure where
  lo : Rat
  hi : Rat
  lower : R.rat lo ≤ Joint.coefficient
  upper : Joint.coefficient ≤ R.rat hi

namespace Enclosure
variable (b : Enclosure)

def mid : Rat := (b.lo + b.hi) / 2
def radius : Rat := (b.hi - b.lo) / 2

theorem endpoints :
    b.mid - b.radius = b.lo ∧ b.mid + b.radius = b.hi := by
  have x := Rat.div_mul_cancel (a:=b.lo + b.hi) (by decide : (2:Rat) ≠ 0)
  have y := Rat.div_mul_cancel (a:=b.hi - b.lo) (by decide : (2:Rat) ≠ 0)
  unfold mid radius
  grind

theorem encloses :
    R.rat b.mid - R.rat b.radius ≤ Joint.coefficient ∧
    Joint.coefficient ≤ R.rat b.mid + R.rat b.radius := by
  rw [R.sub_rat, R.add_rat, b.endpoints.1, b.endpoints.2]
  exact ⟨b.lower, b.upper⟩

/-- Maximum absolute error, inclusive. This check never runs the full search. -/
def quick (ε : Rat) : Option Rat := if b.radius ≤ ε then some b.mid else none

theorem quick_iff (ε z : Rat) : b.quick ε = some z ↔ b.radius ≤ ε ∧ b.mid = z := by
  unfold quick
  split <;> simp_all

theorem quick_correct {ε z : Rat} (h : b.quick ε = some z) :
    R.rat z - R.rat ε ≤ Joint.coefficient ∧ Joint.coefficient ≤ R.rat z + R.rat ε := by
  obtain ⟨small,rfl⟩ := (b.quick_iff ε z).mp h
  have e := b.endpoints
  rw [R.sub_rat, R.add_rat]
  exact ⟨Std.le_trans ((Joint.le_rat _ _).mpr (by grind)) b.lower,
    Std.le_trans b.upper ((Joint.le_rat _ _).mpr (by grind))⟩

/-- At precision k the absolute error must be strictly less than 2⁻ᵏ.
The caller chooses the number d of initial precisions that the midpoint covers. -/
def Covers (d : Nat) : Prop := ∀ k < d, b.radius < unitAt k

def estimate (d : Nat) : Nat → Nat → Option Rat :=
  Shortcut.cached d b.mid Frame.Decoder72.estimate

theorem immediate {d k : Nat} (hk : k < d) (fuel : Nat) :
    b.estimate d k fuel = some b.mid := ite_eq_left hk

theorem accurate {d k fuel : Nat} {z : Rat} (hd : b.Covers d)
    (h : b.estimate d k fuel = some z) :
    R.rat z - R.rat (unitAt k) < Joint.coefficient ∧
    Joint.coefficient < R.rat z + R.rat (unitAt k) := by
  unfold estimate Shortcut.cached at h
  split at h
  · rename_i hk
    obtain rfl := Option.some.inj h
    have p := hd k hk
    have e := b.endpoints
    rw [R.sub_rat, R.add_rat]
    exact ⟨Std.lt_of_lt_of_le ((R.lt_rat _ _).mpr (by grind)) b.lower,
      Std.lt_of_le_of_lt b.upper ((R.lt_rat _ _).mpr (by grind))⟩
  · exact ComputeResult.widen (Frame.Decoder72.returned h)

theorem answers (d k : Nat) : ∃ fuel z, b.estimate d k fuel = some z := by
  by_cases hk : k < d
  · exact ⟨0,b.mid,b.immediate hk 0⟩
  obtain ⟨n,h⟩ := ComputeResult.terminates_of_complete Frame.Plan81.table_complete k
  exact ⟨n,by simpa only [estimate,Shortcut.cached,ite_eq_right hk] using
    (Option.isSome_iff_exists.mp h)⟩

/-- Machine code for trying budgets in order on the modified estimator. -/
noncomputable def program (d : Nat) : Code :=
  find (Shortcut.program d b.mid CodeOf.EH26.ComputeProgram.output)

/-- One machine computes an approximation at every precision. Its answer is
the midpoint throughout the designated initial segment. -/
theorem computes {d : Nat} (hd : b.Covers d) :
    ∃ f : Nat → Rat, (∀ k, Eval (b.program d) k (Data.code (f k))) ∧
      (∀ k < d, f k = b.mid) ∧
      ∀ k, R.rat (f k) - R.rat (unitAt k) < Joint.coefficient ∧
        Joint.coefficient < R.rat (f k) + R.rat (unitAt k) := by
  have calls := Shortcut.calls ComputeResult.estimate_calls d b.mid
  have ex : ∀ k, ∃ z, Eval (b.program d) k (Data.code (z : Rat)) ∧
      (k < d → z = b.mid) ∧ R.rat z - R.rat (unitAt k) < Joint.coefficient ∧
        Joint.coefficient < R.rat z + R.rat (unitAt k) := by
    intro k
    obtain ⟨n,z,ok,no⟩ := first_value calls (b.answers d k)
    refine ⟨z,find_eval calls ok no,fun hk => ?_,b.accurate hd ok⟩
    exact Option.some.inj (ok.symm.trans (b.immediate hk n))
  exact ⟨fun k => (ex k).choose, fun k => (ex k).choose_spec.1,
    fun k => (ex k).choose_spec.2.1, fun k => (ex k).choose_spec.2.2⟩

end Enclosure
end EH838
