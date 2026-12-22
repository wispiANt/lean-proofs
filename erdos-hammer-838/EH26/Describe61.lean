module

public import EH26.Describe60Reads

/-! Realize a direction at an anchored size by clearing denominators in
a list of generators in the original group. Only integer rows on the
generators have to be checked. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Describe61
open Std Lean.Grind Sweep Sweep.Flags Linear Group58 Group54 Pivot54
variable {G I : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G] {d : Directions I} {g : G}

abbrev lift (x : Coef I) : Flags.Col Unit I := fun _ => x

structure Layer (d : Directions I) (g : G) where
  cols : List (Flags.Col Unit I)
  values : List G
  spans : ∀ x : Coef I, Span cols (lift x)
  signs : Signs d [()] cols values
  upper : ∀ p, Bounded (magnitude (dot p values)) g
  lower : ∀ p, dot p values ≠ 0 → Bounded g (magnitude (dot p values))

namespace Layer
variable (l : Layer d g) (div : Divisible G) (stable : Stable d)

def read (x : Coef I) := (exists_value (X := l.values) div (l.spans x)).choose

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem graph (x : Coef I) : Graph l.cols l.values (lift x) (l.read div x) :=
  (exists_value div (l.spans x)).choose_spec

include stable in
theorem additive (x y : Coef I) :
    l.read div (plus x y) = l.read div x + l.read div y :=
  (l.graph div (plus x y)).unique ((l.graph div x).add (l.graph div y)) stable l.signs

include stable in
theorem polarity_eq (x : Coef I) : d.sign x = polarity (l.read div x) := by
  have h := (l.graph div x).signs stable l.signs
  simp only [Directions.leading,lift] at h
  cases e : d.sign x <;> simp [e,polarity] at h ⊢ <;> grind

end Layer

theorem stable_rat : Stable rational := by
  intro n hn x
  change sgn ((n : Rat) * x ()) = sgn (x ())
  have pos := Rat.natCast_pos.mpr hn
  rcases LinearOrder.trichotomy 0 (x ()) with h | h | h
  · rw [sgn_pos (OrderedRing.mul_pos pos h),sgn_pos h]
  · rw [← h,Semiring.mul_zero]
  · rw [sgn_neg (OrderedRing.mul_neg_of_pos_of_neg pos h),sgn_neg h]

abbrev one : Flags.Col Unit Unit := fun _ _ => 1

theorem singleton_sign (hg : 0 < g) : Signs rational [()] [one] [g] := by
  intro p
  change (Option.or (sgn (dot p [(1:Rat)])) none = some false ↔ dot p [g] < 0) ∧
    (Option.or (sgn (dot p [(1:Rat)])) none = some true ↔ 0 < dot p [g])
  cases p with
  | nil => simp [Linear.dot,sgn,Preorder.lt_irrefl]
  | cons m p =>
    simp only [Linear.dot,Linear.empty,AddCommMonoid.add_zero]
    have pos (n : Nat) : 0 < (n+1) • g := by
      have h := (scale_lt n).mpr hg
      rwa [NatModule.nsmul_zero] at h
    have rat (n : Nat) : 0 < (n+1) • (1 : Rat) := by
      have h := (scale_lt n).mpr (show (0:Rat) < 1 by decide)
      rwa [NatModule.nsmul_zero] at h
    match m with
    | 0 => simp [IntModule.zero_zsmul,sgn,Preorder.lt_irrefl]
    | Int.ofNat (n+1) =>
      simp only [Int.ofNat_eq_natCast,IntModule.zsmul_natCast_eq_nsmul,sgn_pos (rat n)]
      have := pos n
      grind
    | Int.negSucc n =>
      rw [show Int.negSucc n = -((n+1:Nat):Int) from rfl]
      simp only [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
      have := rat n
      rw [sgn_neg (show -((n+1) • (1:Rat)) < 0 by grind)]
      have := pos n
      grind

def single (hg : 0 < g) : Layer rational g where
  cols := [one]
  values := [g]
  spans x := by
    rw [show lift x = mul (x ()) one by funext j i; cases i; simp [lift,mul,Flags.times,one]]
    exact .scale _ (.gen List.mem_cons_self)
  signs := singleton_sign hg
  upper p := by
    have eq : magnitude g = g := if_neg (by grind)
    cases p with
    | nil => exact bounded_of_le (by rw [Linear.dot,magnitude,if_neg (Preorder.lt_irrefl _)]; exact Preorder.le_of_lt hg)
    | cons m p =>
      simp only [Linear.dot,Linear.empty,AddCommMonoid.add_zero]
      simpa only [eq] using scale_bound m g
  lower p h := by
    have eq : magnitude g = g := if_neg (by grind)
    cases p with
    | nil => exact False.elim (h rfl)
    | cons m p =>
      simp only [Linear.dot,Linear.empty,AddCommMonoid.add_zero] at h ⊢
      have nz : m ≠ 0 := fun e => h (by rw [e,IntModule.zero_zsmul])
      simpa only [eq] using (scale_size nz g).2

end EH26.Frame.Describe61
