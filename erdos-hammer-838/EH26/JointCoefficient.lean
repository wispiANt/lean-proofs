module

public import EH26.JointEstimate
public import EH26.JointRatio

/-! A specific coefficient in the same ordered Cauchy real field as
the scalar game. It is defined from the raw nonempty count alone as
its normalized limsup, before any extraction or search assumption. -/

@[expose] public section
noncomputable section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni EH26.Tail
open EH26.Geo.RealPlane (rawF)
open R (rat)

def lowerSet (x : R) :=
  ∃ q, (Geo.cuts (normalized rawF)).belowSup q ∧ x = rat q

theorem member (q : Rat) (h : Geo.tests.belowSup q) : lowerSet (rat q) :=
  ⟨q,by rw [nonempty_eq]; exact h,rfl⟩

theorem above_eighth {q : Rat} (h : q < 1/8) : lowerSet (rat q) := by
  let z := (q+1/8)/2
  have m := Tail.half (q+1/8)
  apply member
  exact (either_cut (show q < z by unfold z; grind)).resolve_right
    (fun a => by have := Geo.eighth _ a; unfold z at *; grind)

theorem dominated {y : Rat} (h : ∀ q, Geo.tests.belowSup q → q ≤ y) :
    R.Upper lowerSet (rat y) := by
  rintro x ⟨q,b,rfl⟩
  rw [nonempty_eq] at b
  exact (le_rat _ _).mpr (h _ b)

theorem exists_coefficient :
    ∃ c, R.Upper lowerSet c ∧ ∀ y, R.Upper lowerSet y → c ≤ y :=
  R.complete _ ⟨_,above_eighth (q:=0) (by decide +kernel)⟩
    ⟨_,dominated Geo.halfBound⟩

def coefficient := exists_coefficient.choose

theorem coefficient_upper {y : Rat} (h : ∀ q, Geo.tests.belowSup q → q ≤ y) :
    coefficient ≤ rat y := exists_coefficient.choose_spec.2 _ (dominated h)

theorem coefficient_lower {x : Rat} (h : ∀ q, Geo.tests.aboveInf q → x ≤ q) :
    rat x ≤ coefficient := by
  change ¬coefficient < rat x
  intro less
  obtain ⟨q,p,r⟩ := R.dense less
  have t := (R.lt_rat _ _).mp r
  let y := (q+x)/2
  have m := Tail.half (q+x)
  have e : q < y ∧ y < x := by unfold y; grind
  have b := (either_cut e.1).resolve_right (fun k => by have := h y k; grind)
  have a : rat q ≤ coefficient := exists_coefficient.choose_spec.1 _ (member q b)
  exact a p

theorem bounds : rat (1/8) ≤ coefficient ∧ coefficient ≤ rat (1/2) :=
  ⟨coefficient_lower Geo.eighth,coefficient_upper Geo.halfBound⟩

theorem strict_lower (q : Rat) :
    rat q < coefficient ↔ Geo.tests.belowSup q := by
  constructor
  · intro lt
    apply Classical.byContradiction
    intro no
    have b := coefficient_upper (y:=q) (fun x h => by
      obtain ⟨w,l,f⟩ := h
      exact Rat.not_lt.mp (fun u => no ⟨w,by grind,f⟩))
    exact b lt
  rintro ⟨w,lt,f⟩
  have m := Tail.half (q+w)
  have b : rat ((q+w)/2) ≤ coefficient :=
    exists_coefficient.choose_spec.1 _ (member _ ⟨w,by grind,f⟩)
  have l := (R.lt_rat q ((q+w)/2)).mpr (by grind)
  grind

end EH26.Joint
