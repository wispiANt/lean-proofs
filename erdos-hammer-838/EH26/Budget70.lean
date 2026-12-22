module

public import EH26.Parser70

/-! A returned budgeted estimate is accurate without any coverage hypothesis.
Only the existence of a successful budget needs a separate argument. -/

@[expose] public section
namespace EH26.Budget70
open EH25.Opt Erdos838.Core Std Cofinal Tail Joint Sweep.Scalar.Field.Uni
open R (rat)
set_option maxHeartbeats 1500000

theorem found (p : Nat → Bool) (i fuel n : Nat) (h : Run60.search p i fuel = some n) :
    p n = true := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ fuel ih =>
    rw [Run60.search] at h
    split at h
    · cases Option.some.inj h; assumption
    · exact ih _ h

variable (t : Test) (s : Sound t)
include s in
theorem step {b c : Box} (fuel : Nat) (e : Encloses Geo.tests b) (lt : b.1 < b.2)
    (h : Run60.step t b fuel = some c) :
    Encloses Geo.tests c ∧ c.1 < c.2 ∧ 3*(c.2-c.1) = 2*(b.2-b.1) := by
  have third := thirds b
  rw [Run60.step,if_pos (show lo b < hi b by grind)] at h
  obtain ⟨n,hn,he⟩ := Option.bind_eq_some_iff.mp h
  have ok := found _ _ _ _ hn
  cases Option.some.inj he
  split
  · rename_i hp
    exact ⟨⟨e.1,high_sound s ⟨n,hp⟩⟩,by simp only; grind⟩
  · rename_i hp
    have lowOK := (Bool.or_eq_true _ _ |>.mp ok).resolve_left hp
    exact ⟨⟨low_sound Later.lift ⟨n,lowOK⟩,e.2⟩,by simp only; grind⟩

include s in
theorem run (k fuel : Nat) (b : Box) (h : Run60.run t k fuel = some b) :
    Encloses Geo.tests b ∧ b.1 < b.2 ∧ b.2 - b.1 < unitAt k := by
  induction k generalizing b with
  | zero =>
    cases Option.some.inj h
    exact ⟨⟨Geo.eighth,Geo.halfBound⟩,by simp only [unitAt]; decide +kernel⟩
  | succ k ih =>
    rw [Run60.run] at h
    obtain ⟨c,hc,hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨ea,la,wa⟩ := ih _ ha
    obtain ⟨ec,lc,wc⟩ := step t s fuel ea la hc
    obtain ⟨eb,lb,wb⟩ := step t s fuel ec lc hb
    have u := twice k
    exact ⟨eb,lb,by grind⟩


theorem returned {parse : Frame.Search57.Parser Nat} (sound : Final63.TableSound parse)
    {k fuel : Nat} {z : Rat} (ok : Run60.estimate parse k fuel = some z) :
    rat z - rat (unitAt k)/2 < coefficient ∧
    coefficient < rat z + rat (unitAt k)/2 := by
  unfold Run60.estimate at ok
  obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  obtain ⟨u,_,narrow⟩ := run _ sound.family.screened _ _ _ hb
  have l : rat b.1 ≤ coefficient := coefficient_lower u.1
  have r : coefficient ≤ rat b.2 := coefficient_upper u.2
  have w : b.2 - b.1 < unitAt k := by have := fits (unit_pos k); grind
  have m := Tail.half (b.1+b.2)
  have j : rat (b.2-b.1) < rat (unitAt k) := (R.lt_rat _ _).mpr w
  have v : rat (mid b)*rat 2 = rat b.1 + rat b.2 := by
    rw [R.mul_rat,R.add_rat]
    exact congrArg rat m
  have d : (rat (unitAt k)/2)*2 = rat (unitAt k) := by
    have e := R.mul_inv (x:=2) (by have := R.pos_one; grind)
    change rat (unitAt k)*(2:R)⁻¹*2 = _
    grind
  rw [← R.sub_rat] at j
  change rat (mid b)*2 = _ at v
  change rat (mid b) - _ < _ ∧ _ < rat (mid b) + _
  grind

end EH26.Budget70
