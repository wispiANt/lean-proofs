module

public import EH25.GeoScale
public import EH25.OptTheorem
public import EH26.GeoTrace

/-!
Strict rational bounds around an exact bit value. This step uses no
logarithm oracle. A located pair comes from a rational power comparison.
-/

@[expose] public section
namespace EH26.Geo.Interval
open EH25.Opt.Log
variable {a : Bit} {f : Seq} {x y : Rat}

/-- Grid choice as in the private between lemma of EH25.OptCompleteness. -/
theorem located (m : a.Match f) (hx : 0 ≤ x) (h : x < y) : a.Lower x ∨ a.Upper y := by
  have he := Rat.mul_pos ((Rat.lt_iff_sub_pos ..).mp h) (Rat.natCast_pos.mpr m.den)
  obtain ⟨p,_,hp,hp'⟩ := huge _ 1 he 0
  have hz := Rat.mul_nonneg (Rat.mul_nonneg hx (Rat.natCast_nonneg (a:=p)))
    (Rat.natCast_nonneg (a:=a.d))
  obtain ⟨u,v⟩ := Erdos838.Core.one_floor (x*p*a.d) 1 hz
  rw [Rat.natCast_ofNat,Rat.mul_one] at u v
  let q := (x*p*a.d).floor.toNat+1
  have t : x*p*a.d < q ∧ (q:Rat) < y*p*a.d := by
    unfold q
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    exact ⟨v,by grind⟩
  rcases (Rat.le_total : a.p^p ≤ (1/2:Rat)^q ∨ (1/2:Rat)^q ≤ a.p^p) with l|r
  · exact .inl ⟨p,q,hp,t.1,l⟩
  · exact .inr ⟨p,q,hp,t.2,r⟩

theorem lower_positive (m : a.Match f) (ne : a.p ≠ 1) : ∃ x : Rat, 0 < x ∧ a.Lower x := by
  have p := m.pos
  have u := m.unit
  have h : 0 < 1-a.p := by grind
  obtain ⟨k,_,hk,b⟩ := huge _ 1 h 0
  have w := EH25.Geo.Cutting.decay _ k (Rat.le_of_lt h) (by grind) (Rat.le_of_lt b)
  rw [show 1-(1-a.p) = a.p by grind] at w
  have d := Rat.mul_pos (Rat.natCast_pos.mpr hk) (Rat.natCast_pos.mpr m.den)
  let z := (1/2:Rat)/((k:Rat)*a.d)
  have eq : z*((k:Rat)*a.d) = 1/2 := Rat.div_mul_cancel (Rat.ne_of_gt d)
  refine ⟨z,(Rat.lt_div_iff d).mpr (by rw [Rat.zero_mul]; decide +kernel),k,1,hk,?_,?_⟩
  · rw [Rat.mul_assoc,eq,Rat.natCast_ofNat]
    decide +kernel
  · rw [Rat.pow_one]
    apply Rat.le_of_mul_le_mul_right _ (show (0:Rat) < 2 by decide +kernel)
    rwa [show (1/2:Rat)*2 = 1 by decide +kernel]

theorem upper_finite (m : a.Match f) : ∃ y, a.Upper y := by
  obtain ⟨q,_,_,gt⟩ := huge _ 1 m.pos 0
  have q2 := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (power_growth q))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at q2
  have u := Rat.mul_le_mul_of_nonneg_right q2 (Rat.le_of_lt m.pos)
  have eq : (1/2:Rat)^q*2^q = 1 := by
    rw [← EH25.Geo.pow_mul,show (1/2:Rat)*2 = 1 by decide +kernel,EH25.Geo.one_pow]
  obtain ⟨s,_,_,hs⟩ := huge _ q (Rat.natCast_pos.mpr m.den) 0
  refine ⟨s,1,q,by decide,?_,?_⟩
  · rwa [Rat.natCast_ofNat,Rat.mul_one]
  · rw [Rat.pow_one]
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=q) (show (0:Rat) < 2 by decide))
    grind

theorem straddle (m : a.Match f) (l : a.Lower x) {e : Rat} (p : 0 < x) (pe : 0 < e) :
    ∃ u, x ≤ u ∧ a.Lower u ∧ a.Upper (u+2*e) := by
  obtain ⟨y,h⟩ := upper_finite m
  obtain ⟨N,_,b⟩ := m.upper h
  obtain ⟨k,_,_,w⟩ := huge e (y-x) pe 0
  have no : ¬a.Lower (x+k*e) := by
    intro low
    obtain ⟨D,_,t⟩ := m.lower low
    have i := b (N+D) (by omega)
    have j := t (N+D) (by omega)
    grind
  obtain ⟨j,v,mn⟩ := least (P:=fun j => ¬a.Lower (x+j*e)) ⟨_,no⟩
  cases j with
  | zero => exact False.elim (v (by simpa [Rat.natCast_ofNat,Rat.add_zero] using l))
  | succ j =>
    have p' := Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) (Rat.le_of_lt pe)
    have mid : a.Lower (x+j*e) := Classical.byContradiction fun h =>
      Nat.not_succ_le_self _ (mn j h)
    refine ⟨x+j*e,by grind,mid,?_⟩
    apply Or.resolve_left (located m (x:=x+((j+1:Nat):Rat)*e) ?_ ?_) v
    all_goals rw [Rat.natCast_add,Rat.natCast_ofNat]; grind

end EH26.Geo.Interval
