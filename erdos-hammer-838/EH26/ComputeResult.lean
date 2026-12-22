module

public import EH26.ComputeProgram
public import EH26.ComputeSearch

@[expose] public section
namespace EH26.ComputeResult
open ComputeMachine ComputeRelation ComputeSearch ComputeProgram
open Sweep.Scalar.Field.Uni Tail
open R (rat)
open Frame (Decoder72.parse Decoder72.estimate)

/-! ## The relations of plain data are the notation itself -/

/-- `R` relates `x` to its own notation and to nothing else. -/
def Exact {α : Type} [Data α] (R : Val → α → Prop) : Prop := ∀ v x, R v x ↔ v = Data.code x

theorem exact_nat : Exact RelOf.Nat := fun _ _ => Iff.rfl

theorem exact_int : Exact RelOf.Int := by
  intro v x
  cases x <;> exact ⟨fun ⟨r,h,k,_⟩ => by cases k; exact h,fun h => ⟨_,h,rfl,trivial⟩⟩

theorem exact_pair {α β : Type} [Data α] [Data β] {A : Val → α → Prop} {B : Val → β → Prop}
    (ha : Exact A) (hb : Exact B) : Exact (RelOf.Prod.{0,0} α A β B) := by
  rintro v ⟨x,y⟩
  constructor
  · rintro ⟨r,s,h,k,l,_⟩
    rw [(ha _ _).mp k,(hb _ _).mp l] at h
    exact h
  · exact fun h => ⟨_,_,h,(ha _ _).mpr rfl,(hb _ _).mpr rfl,trivial⟩

theorem exact_option {α : Type} [Data α] {A : Val → α → Prop} (ha : Exact A) :
    Exact (RelOf.Option.{0} α A) := by
  rintro v (_|x)
  · exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
  · constructor
    · rintro ⟨r,h,k,_⟩
      rw [(ha _ _).mp k] at h
      exact h
    · exact fun h => ⟨_,h,(ha _ _).mpr rfl,trivial⟩

/-- A realizer of a function on plain data computes it. -/
theorem calls {α β γ : Type} [Data α] [Data β] [Data γ] {A : Val → α → Prop}
    {B : Val → β → Prop} {C : Val → γ → Prop} (ha : Exact A) (hb : Exact B) (hc : Exact C)
    {f : α → β → γ} {c : Code} (h : ∀ e, Rz e c (Fn A fun _ => Fn B fun _ => C) f) : Calls c f := by
  intro e a b x y ea eb
  have pa : Rz e a A x := ⟨_,ea,(ha _ _).mpr rfl⟩
  have pb : Rz e b B y := ⟨_,eb,(hb _ _).mpr rfl⟩
  have first := Rz.app (Ra:=A) (Rb:=fun _ => Fn B fun _ => C) (f:=f) (h e) pa
  obtain ⟨v,ev,r⟩ := Rz.app (Ra:=B) (Rb:=fun _ => C) (f:=f x) first pb
  exact (hc _ _).mp r ▸ ev

/-! ## Unconditional statements -/

theorem output_calls : Calls CodeOf.EH26.ComputeProgram.output output :=
  calls exact_nat exact_nat (exact_option (exact_pair exact_int exact_nat))
    ProofOf.EH26.ComputeProgram.output

theorem output_code (k n : Nat) :
    Data.code (output k n) = Data.code (Decoder72.estimate k n) := by
  unfold output
  cases Decoder72.estimate k n <;> rfl

/-- The estimator is given by one explicit program. -/
theorem estimate_calls : Calls CodeOf.EH26.ComputeProgram.output Decoder72.estimate :=
  fun e a b x y ha hb => output_code x y ▸ output_calls e a b x y ha hb

/-- Try the budgets 0, 1, 2, ... until the estimator answers. -/
noncomputable def approximant : Code := find CodeOf.EH26.ComputeProgram.output

/-- The remaining hypothesis: at every precision some budget succeeds. -/
def Terminates : Prop := ∀ k, ∃ fuel, (Decoder72.estimate k fuel).isSome

theorem halts (k : Nat) : Halts approximant k ↔ ∃ fuel, (Decoder72.estimate k fuel).isSome := by
  rw [approximant,halts_iff estimate_calls]
  exact exists_congr fun _ => Option.isSome_iff_exists.symm

/-- **Correctness without termination.** The program returns only rationals
within half a unit of the coefficient, and it halts on `k` exactly when
some budget succeeds. No hypothesis. -/
theorem search_correct :
    (∀ k w, Eval approximant k w → ∃ z : Rat, w = Data.code z ∧
      rat z - rat (unitAt k)/2 < Joint.coefficient ∧
      Joint.coefficient < rat z + rat (unitAt k)/2) ∧
    ∀ k, Halts approximant k ↔ ∃ fuel, (Decoder72.estimate k fuel).isSome := by
  refine ⟨fun k w h => ?_,halts⟩
  obtain ⟨n,z,ok,_,eq⟩ := value estimate_calls h
  exact ⟨z,eq,Frame.Decoder72.returned ok⟩

/-- The hypothesis says exactly that this one program is total. -/
theorem total_iff : (∀ k : Nat, Halts approximant k) ↔ Terminates := forall_congr' halts

/-! ## What termination adds -/

/-- A real is computable when one program returns, for each `k`, a rational
within `1/2^k` of it. -/
def ComputableReal (c : R) : Prop :=
  ∃ f : Nat → Rat, Computable f ∧
    ∀ k, rat (f k) - rat (unitAt k) < c ∧ c < rat (f k) + rat (unitAt k)

theorem widen {z : Rat} {k : Nat} {c : R}
    (b : rat z - rat (unitAt k)/2 < c ∧ c < rat z + rat (unitAt k)/2) :
    rat z - rat (unitAt k) < c ∧ c < rat z + rat (unitAt k) := by
  have p : (0 : R) < rat (unitAt k) := (R.lt_rat 0 _).mpr (unit_pos k)
  have two : rat (unitAt k) = rat (unitAt k)/2 + rat (unitAt k)/2 := by grind
  generalize rat (unitAt k)/2 = h at b two
  rw [two] at p ⊢
  constructor <;> grind

/-- **Conditional.** If the search terminates, the leading coefficient of
Erdős–Hammer #838 is a computable real. -/
theorem computable_real (h : Terminates) : ComputableReal Joint.coefficient := by
  have ex : ∀ k, ∃ z : Rat, Eval approximant k (Data.code z) ∧
      rat z - rat (unitAt k)/2 < Joint.coefficient ∧
      Joint.coefficient < rat z + rat (unitAt k)/2 := by
    intro k
    obtain ⟨w,e⟩ := total_iff.mpr h k
    obtain ⟨z,rfl,b⟩ := search_correct.1 k w e
    exact ⟨z,e,b⟩
  refine ⟨fun k => (ex k).choose,⟨approximant,fun k => (ex k).choose_spec.1⟩,fun k => ?_⟩
  exact widen (ex k).choose_spec.2

/-- The weakest known sufficient condition: marked competitive families
are found at arbitrarily large sizes. -/
theorem terminates_of_frequent (h : Cofinal.Frequent (Final63.yes Decoder72.parse)) : Terminates := by
  intro k
  obtain ⟨z,r,_⟩ := Final63.certified Decoder72.parse Frame.Decoder72.sound.family.screened h k
  obtain ⟨N,hN⟩ := r.2
  exact ⟨N,Option.isSome_iff_exists.mpr ⟨z,hN N (Nat.le_refl N)⟩⟩

/-- Parser completeness implies termination. -/
theorem terminates_of_complete (h : Final63.TableComplete Decoder72.parse) : Terminates :=
  terminates_of_frequent h.family.frequent

theorem computable_real_of_complete (h : Final63.TableComplete Decoder72.parse) :
    ComputableReal Joint.coefficient := computable_real (terminates_of_complete h)

end EH26.ComputeResult
