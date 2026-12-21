module

public import EH26.UniQuotient
public import EH26.UniSample

@[expose] public section

/-! Ordered field operations on the Cauchy quotient. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

namespace R

theorem pos_seq (a : Seq) : 0 < ofSeq a ↔ Pos a.val := by
  change Pos (fun n => a n - 0) ↔ _
  rw [show (fun n => a n - 0) = a.val by funext n; grind]

theorem mul_pos {x y : R} (h : 0 < x) (k : 0 < y) : 0 < x*y := by
  obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y
  obtain ⟨u,hu,t⟩ := (pos_seq a).mp h
  obtain ⟨v,hv,s⟩ := (pos_seq b).mp k
  rw [mul_seq,pos_seq]
  refine ⟨u*v,Rat.mul_pos hu hv,(t.and s).mono ?_⟩
  intro n hn
  change u*v ≤ a n * b n
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hn.1 (Rat.le_of_lt hv))
    (Rat.mul_le_mul_of_nonneg_left hn.2 (by grind))

theorem pos_one : (0:R) < 1 := (lt_rat 0 1).mpr (by decide)

theorem inv_pos_exists (x : R) (h : 0 < x) : ∃ y, x*y = 1 := by
  obtain ⟨a,rfl⟩ := rep x
  have p := (pos_seq a).mp h
  let b : Seq := ⟨fun n => (a n)⁻¹,Seq.inv_ok a p⟩
  refine ⟨ofSeq b,Quotient.sound (s:=Seq.equiv) (a:=a.mul b) (b:=Seq.const 1)
    (Seq.same_of_event ?_)⟩
  exact p.strict.mono (fun n hn => Rat.mul_inv_cancel (a n) (by grind))

theorem pos_sub (x y : R) : 0 < y-x ↔ x < y := by
  obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y
  change 0 < ofSeq (Seq.add b a.neg) ↔ _
  rw [pos_seq,lt_seq]
  simp only [Rat.sub_eq_add_neg]; rfl

instance : Lean.Grind.OrderedRing R where
  add_le_left_iff {x y} z := by
    obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; obtain ⟨c,rfl⟩ := rep z
    exact not_congr (Seq.add_lt b a c).symm
  zero_lt_one := pos_one
  mul_lt_mul_of_pos_left {a b c} h k := by
    have w := mul_pos k ((pos_sub _ _).mpr h)
    rw [show c*(b-a) = c*b - c*a by grind] at w
    exact (pos_sub _ _).mp w
  mul_lt_mul_of_pos_right {a b c} h k := by
    have w := mul_pos k ((pos_sub _ _).mpr h)
    rw [show c*(b-a) = b*c - a*c by grind] at w
    exact (pos_sub _ _).mp w

theorem inv_exists (x : R) (h : x ≠ 0) : ∃ y, x*y = 1 := by
  by_cases t : 0 < x
  · exact inv_pos_exists x t
  obtain ⟨y,k⟩ := inv_pos_exists (-x) (by grind)
  exact ⟨-y,by grind⟩

instance : Inv R := ⟨fun x => if h : x = 0 then 0 else (inv_exists x h).choose⟩
instance : Div R := ⟨fun x y => x*y⁻¹⟩
theorem inv_zero : (0:R)⁻¹ = 0 := dite_eq_left rfl
theorem mul_inv {x : R} (h : x ≠ 0) : x*x⁻¹ = 1 := by
  have e : x⁻¹ = (inv_exists x h).choose := dite_eq_right h
  rw [e]; exact (inv_exists x h).choose_spec
theorem inv_inv (x : R) : (x⁻¹)⁻¹ = x := by
  by_cases h : x = 0
  · rw [h,inv_zero,inv_zero]
  have k := mul_inv h
  have := pos_one
  have t : x⁻¹ ≠ 0 := by intro e; rw [e] at k; grind
  have := mul_inv t
  grind

instance : HPow R Int R := ⟨fun a n =>
  match n with
  | Int.ofNat k => a ^ k
  | Int.negSucc k => (a ^ (k+1))⁻¹⟩

instance : Lean.Grind.Field R where
  toCommRing := inferInstance
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by have := pos_one; grind
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a n := by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        change (1:R) = (1:R)⁻¹
        have k := mul_inv (x:=1) (by have := pos_one; grind)
        grind
      | succ _ => rfl
    | negSucc k => exact (inv_inv (a ^ (k+1))).symm

end R
end EH26.Sweep.Scalar.Field.Uni
