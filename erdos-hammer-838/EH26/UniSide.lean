module

public import EH26.UniFactor

/-! Intervals and one-sided signs. IVT is the only real closure input. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

def IVT (F : Type) [Lean.Grind.Field F] [LT F] : Prop :=
  ∀ (p : P F) (a b : F), a < b → p a * p b < 0 → ∃ x, a < x ∧ x < b ∧ p x = 0

def before (b : Bool) (x y : F) : Prop := if b then y < x else x < y
theorem trans {b : Bool} {x y z : F} (h : before b x y) (k : before b y z) :
    before b x z := by cases b <;> simp only [before,↓reduceIte,Bool.false_eq_true] at * <;> grind
theorem total (b : Bool) (x y : F) : before b x y ∨ x = y ∨ before b y x := by
  cases b <;> simp [before] <;> grind
theorem irr (b : Bool) (x : F) : ¬before b x x := by cases b <;> simp [before] <;> grind
theorem next (b : Bool) (x : F) : ∃ y, before b x y := by
  have := OrderedRing.zero_lt_one (R:=F)
  cases b
  · exact ⟨x+1,by simp [before]; grind⟩
  · exact ⟨x-1,by simp [before]; grind⟩

theorem between {x y : F} (h : x < y) : ∃ z, x < z ∧ z < y := by
  have := OrderedRing.zero_lt_one (R:=F)
  have e := Lean.Grind.Field.mul_inv_cancel (a:=(1:F)+1) (by grind)
  let z := (x+y)*((1:F)+1)⁻¹
  have w : z + z = x + y := by unfold z; grind
  exact ⟨z,by grind⟩
theorem mid {b : Bool} {x y : F} (h : before b x y) : ∃ z, before b x z ∧ before b z y := by
  cases b
  · exact between h
  · obtain ⟨z,u,v⟩ := between (x:=y) (y:=x) h; exact ⟨z,v,u⟩

theorem bound (b : Bool) (xs : List F) : ∃ y, ∀ x ∈ xs, before b x y := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨y,h⟩ := ih
    rcases total b a y with t|rfl|t
    · exact ⟨y,by simp [t]; exact h⟩
    · obtain ⟨z,k⟩ := next b a
      exact ⟨z,by simp [k]; exact fun x hx => trans (h x hx) k⟩
    · obtain ⟨z,k⟩ := next b a
      exact ⟨z,by simp [k]; exact fun x hx => trans (h x hx) (trans t k)⟩

theorem gap (b : Bool) (x : F) (xs : List F) :
    ∃ y, before b x y ∧ ∀ z ∈ xs, before b x z → ¬before b z y := by
  induction xs with
  | nil => obtain ⟨y,h⟩ := next b x; exact ⟨y,h,by simp⟩
  | cons a l ih =>
    obtain ⟨y,h,t⟩ := ih
    by_cases e : before b x a ∧ before b a y
    · refine ⟨a,e.1,fun z hz u v => ?_⟩
      cases List.mem_cons.mp hz with
      | inl k => subst z; exact irr _ _ v
      | inr k => exact t z k u (trans v e.2)
    · refine ⟨y,h,fun z hz u v => ?_⟩
      cases List.mem_cons.mp hz with
      | inl k => subst z; exact e ⟨u,v⟩
      | inr k => exact t z k u v

def Near (b : Bool) (x : F) (A : F → Prop) : Prop :=
  ∃ y, before b x y ∧ ∀ z, before b x z → before b z y → A z

variable {b : Bool} {x : F} {A B : F → Prop}
omit [Lean.Grind.Field F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem Near.mono (h : Near b x A) (t : ∀ z, A z → B z) : Near b x B := by
  obtain ⟨y,k,m⟩ := h; exact ⟨y,k,fun z u v => t z (m z u v)⟩

theorem Near.and (h : Near b x A) (k : Near b x B) : Near b x (fun z => A z ∧ B z) := by
  obtain ⟨y,t,m⟩ := h
  obtain ⟨w,s,n⟩ := k
  rcases total b y w with r|rfl|r
  · exact ⟨y,t,fun z u v => ⟨m z u v,n z u (trans v r)⟩⟩
  · exact ⟨y,t,fun z u v => ⟨m z u v,n z u v⟩⟩
  · exact ⟨w,s,fun z u v => ⟨m z u (trans v r),n z u v⟩⟩

theorem Near.some (h : Near b x A) : ∃ z, before b x z ∧ A z := by
  obtain ⟨y,t,m⟩ := h
  obtain ⟨z,u,v⟩ := mid t
  exact ⟨z,u,m z u v⟩

theorem Near.inside {y : F} (h : Near b x A) (t : before b x y) :
    ∃ z, before b x z ∧ before b z y ∧ A z := by
  have k : Near b x (fun z => before b z y) := ⟨y,t,fun _ _ v => v⟩
  exact (k.and h).some

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sign_eq {a c : F} (h : sg a = sg c) : sign a = sign c := by
  unfold sg at h
  generalize sign a = u at *; generalize sign c = v at *; cases u <;> cases v <;> grind [Sign.val]

theorem opposite {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (h : sg a ≠ sg c) :
    a * c < 0 := by
  by_cases u : a < 0
  · by_cases v : c < 0
    · exact (h ((sg_neg u).trans (sg_neg v).symm)).elim
    · exact OrderedRing.mul_neg_of_neg_of_pos u (by grind)
  · have w : 0 < a := by grind
    by_cases v : c < 0
    · exact OrderedRing.mul_neg_of_pos_of_neg w v
    · exact (h ((sg_pos w).trans (sg_pos (a:=c) (by grind)).symm)).elim

variable (iv : IVT F)
include iv
theorem const_sign {p : P F} {y : F} (h : before b x y) (hx : p x ≠ 0) (hy : p y ≠ 0)
    (k : ∀ z, before b x z → before b z y → p z ≠ 0) : sg (p x) = sg (p y) := by
  apply Classical.byContradiction; intro t
  cases b
  · obtain ⟨z,u,v,e⟩ := iv p x y h (opposite hx hy t)
    exact k _ u v e
  · obtain ⟨z,u,v,e⟩ := iv p y x h (opposite hy hx (Ne.symm t))
    exact k _ v u e

theorem near_unit (b : Bool) {p : P F} (h : p x ≠ 0) :
    Near b x (fun z => sg (p z) = sg (p x)) := by
  obtain ⟨y,t,m⟩ := gap b x p.roots
  have hp : p ≠ 0 := by rintro rfl; exact h rfl
  have nz : ∀ z, before b x z → before b z y → p z ≠ 0 :=
    fun z u v e => m z ((p.mem z).mpr ⟨hp,e⟩) u v
  exact ⟨y,t,fun z u v => (const_sign iv u h (nz _ u v)
    (fun w s r => nz w s (trans r v))).symm⟩

theorem near_sign (b : Bool) (x : F) (p : P F) : ∃ n : Int, Near b x (fun z => sg (p z) = n) := by
  by_cases hp : p = 0
  · subst p; obtain ⟨y,t⟩ := next b x; exact ⟨sg (0:F),y,t,fun _ _ _ => rfl⟩
  obtain ⟨y,t,m⟩ := gap b x p.roots
  have nz : ∀ z, before b x z → before b z y → p z ≠ 0 :=
    fun z u v e => m z ((p.mem z).mpr ⟨hp,e⟩) u v
  obtain ⟨w,s,r⟩ := mid t
  exact ⟨sg (p w),w,s,fun z u v => const_sign iv v (nz _ u (trans v r)) (nz _ s r)
    (fun a d e => nz a (trans u d) (trans e r))⟩

def side (b : Bool) (x : F) (p : P F) := (near_sign iv b x p).choose
theorem side_spec (b : Bool) (x : F) (p : P F) :
    Near b x (fun z => sg (p z) = side iv b x p) := (near_sign iv b x p).choose_spec

theorem side_eq {p : P F} {n : Int} (h : Near b x (fun z => sg (p z) = n)) :
    side iv b x p = n := by
  obtain ⟨_,_,u,v⟩ := ((side_spec iv b x p).and h).some
  exact u.symm.trans v

theorem side_unit (b : Bool) {p : P F} (h : p x ≠ 0) :
    side iv b x p = sg (p x) := side_eq iv (near_unit iv b h)

theorem side_mul (b : Bool) (x : F) (p q : P F) :
    side iv b x (p*q) = side iv b x p * side iv b x q :=
  side_eq iv (((side_spec iv b x p).and (side_spec iv b x q)).mono
    fun z h => by rw [val_mul,sg_mul,h.1,h.2])

theorem side_sq (b : Bool) (x : F) {p : P F} (h : p ≠ 0) :
    side iv b x p * side iv b x p = 1 := by
  obtain ⟨y,t,m⟩ := gap b x p.roots
  obtain ⟨z,u,v,e⟩ := (side_spec iv b x p).inside t
  rw [← e]; exact sg_sq (fun k => m z ((p.mem z).mpr ⟨h,k⟩) u v)

theorem side_lin (b : Bool) (a : F) :
    side iv b a (lin a) = if b then -1 else 1 := by
  obtain ⟨x,h,e⟩ := (side_spec iv b a (lin a)).some
  rw [← e,val_lin]; cases b
  · change a < x at h; exact sg_pos (by grind)
  · change x < a at h; exact sg_neg (by grind)

end P
end EH26.Sweep.Scalar.Field.Uni
