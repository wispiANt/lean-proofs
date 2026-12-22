module

public import EH26.JointCoefficient

/-! Convergence in the ordered Cauchy real field from cheap extraction
alone. Neither a positive stream nor a decision procedure is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni EH26.Tail
open R (rat)

theorem strict_upper (h : Lift) (q : Rat) :
    coefficient < rat q ↔ Geo.tests.aboveInf q := by
  constructor
  · intro lt
    obtain ⟨x,p,r⟩ := R.dense lt
    exact (either_cut ((R.lt_rat _ _).mp r)).resolve_left
      (fun u => by have := (strict_lower x).mpr u; grind)
  rintro ⟨w,lt,f⟩
  let y := (w+q)/2
  have m := Tail.half (w+q)
  have r : w < y ∧ y < q := by unfold y; grind
  have l : coefficient ≤ rat y :=
    coefficient_upper fun _ u => low_sound h (detect u) y ⟨w,r.1,f⟩
  have := (R.lt_rat _ _).mpr r.2
  grind

def Converges (u : Nat → R) (c : R) :=
  ∀ ε : R, 0 < ε → Eventually fun n => c-ε < u n ∧ u n < c+ε

private theorem surrounds (c : R) {ε : R} (p : 0 < ε) :
    ∃ x y : Rat, c-ε < rat x ∧ rat x < c ∧ c < rat y ∧ rat y < c+ε := by
  obtain ⟨x,l,b⟩ := R.dense (show c-ε < c by grind)
  obtain ⟨y,r,u⟩ := R.dense (show c < c+ε by grind)
  exact ⟨x,y,l,b,r,u⟩

theorem limit_of_upper (uCut : ∀ q, coefficient < rat q ↔ Geo.tests.aboveInf q)
    {f : Nat → Nat} (c : Count f) :
    Converges (ratio f) coefficient := by
  intro ε p
  obtain ⟨x,y,l,b,r,u⟩ := surrounds coefficient p
  obtain ⟨z,z1,z2⟩ := R.dense b
  obtain ⟨w,w1,w2⟩ := R.dense r
  have box : Erdos838.Core.Encloses (Geo.cuts (normalized f)) (z,w) := by
    rw [c.eq]
    constructor
    · intro q a
      have := (uCut _).mpr a
      exact Rat.le_of_lt ((R.lt_rat z q).mp (by grind))
    · intro q a
      have := (strict_lower _).mpr a
      exact Rat.le_of_lt ((R.lt_rat q w).mp (by grind))
  have left := (R.lt_rat ..).mp z1
  have right := (R.lt_rat ..).mp w2
  let δ := min ((z-x)/2) ((y-w)/2)
  have g : 0 < δ ∧ x+δ < z ∧ w < y-δ := by
    have := Tail.half (z-x)
    have := Tail.half (y-w)
    change 0 < (if (z-x)/2 ≤ (y-w)/2 then (z-x)/2 else (y-w)/2) ∧ _
    unfold δ
    rw [show min ((z-x)/2) ((y-w)/2) =
      (if (z-x)/2 ≤ (y-w)/2 then (z-x)/2 else (y-w)/2) from rfl]
    split <;> grind
  have v := tail box (l:=x+δ) (u:=y-δ) g.2.1 g.2.2
  have a := round_tail (f:=f) (by rw [c.eq]; exact Geo.capBound) g.1
  have n : Eventually (fun n => 2 ≤ n) := ⟨2,fun _ j => j⟩
  apply ((v.both a).both n).map
  rintro m ⟨⟨k,j⟩,hm⟩
  have t := sandwich f hm
  have i := (R.lt_rat x (outer f m).1).mpr (by grind)
  have o := (R.lt_rat (outer f m).2 y).mpr (by grind)
  grind

theorem limit (h : Lift) {f : Nat → Nat} (c : Count f) :
    Converges (ratio f) coefficient :=
  limit_of_upper (strict_upper h) c

end EH26.Joint
