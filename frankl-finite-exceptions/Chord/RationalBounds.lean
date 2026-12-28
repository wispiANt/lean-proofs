module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Chord.RationalBounds

structure Interval where
  lo : ℚ
  hi : ℚ
  valid : Bool := true

abbrev Box := Fin 3 → Interval

def Holds (a : Interval) (x : ℝ) : Prop :=
  a.valid = true → (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def Interval.point (x : ℚ) : Interval := ⟨x, x, true⟩

def Interval.neg (a : Interval) : Interval := ⟨-a.hi, -a.lo, a.valid⟩

def Interval.add (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi, a.valid && b.valid⟩

def Interval.mul (a b : Interval) : Interval :=
  let ll := a.lo * b.lo
  let lh := a.lo * b.hi
  let hl := a.hi * b.lo
  let hh := a.hi * b.hi
  ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh), a.valid && b.valid⟩

def Interval.inv (a : Interval) : Interval :=
  ⟨a.hi⁻¹, a.lo⁻¹, a.valid && decide (0 < a.lo)⟩

def Interval.le (a b : Interval) : Bool := a.valid && b.valid && decide (a.hi ≤ b.lo)

def Interval.lt (a b : Interval) : Bool := a.valid && b.valid && decide (a.hi < b.lo)

variable {a b : Interval} {x y : ℝ}

theorem Holds.neg (ha : Holds a x) : Holds a.neg (-x) := by
  intro hv
  obtain ⟨hl, hh⟩ := ha hv
  simp only [Interval.neg, Rat.cast_neg]
  exact ⟨neg_le_neg hh, neg_le_neg hl⟩

theorem Holds.add (ha : Holds a x) (hb : Holds b y) : Holds (a.add b) (x + y) := by
  intro hv
  obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp hv
  simp only [Interval.add, Rat.cast_add]
  exact ⟨add_le_add (ha av).1 (hb bv).1, add_le_add (ha av).2 (hb bv).2⟩

private theorem mul_lower {al ah bl bh x y : ℝ} (hal : al ≤ x) (hah : x ≤ ah)
    (hbl : bl ≤ y) (hbh : y ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ x * y := by
  by_cases hy : 0 ≤ y
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hal hy)
    apply (min_le_left _ _).trans
    by_cases h : 0 ≤ al
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hbl h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hbh (le_of_not_ge h))
  · refine le_trans ?_ (mul_le_mul_of_nonpos_right hah (le_of_not_ge hy))
    apply (min_le_right _ _).trans
    by_cases h : 0 ≤ ah
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hbl h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hbh (le_of_not_ge h))

private theorem mul_upper {al ah bl bh x y : ℝ} (hal : al ≤ x) (hah : x ≤ ah)
    (hbl : bl ≤ y) (hbh : y ≤ bh) :
    x * y ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  by_cases hy : 0 ≤ y
  · refine (mul_le_mul_of_nonneg_right hah hy).trans ?_
    apply le_trans ?_ (le_max_right _ _)
    by_cases h : 0 ≤ ah
    · exact (mul_le_mul_of_nonneg_left hbh h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hbl (le_of_not_ge h)).trans (le_max_left _ _)
  · refine (mul_le_mul_of_nonpos_right hal (le_of_not_ge hy)).trans ?_
    apply le_trans ?_ (le_max_left _ _)
    by_cases h : 0 ≤ al
    · exact (mul_le_mul_of_nonneg_left hbh h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hbl (le_of_not_ge h)).trans (le_max_left _ _)

theorem Holds.mul (ha : Holds a x) (hb : Holds b y) : Holds (a.mul b) (x * y) := by
  intro hv
  obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨al, ah⟩ := ha av
  obtain ⟨bl, bh⟩ := hb bv
  simp only [Interval.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨mul_lower al ah bl bh, mul_upper al ah bl bh⟩

theorem Holds.inv (ha : Holds a x) : Holds a.inv x⁻¹ := by
  intro hv
  obtain ⟨av, hv⟩ := Bool.and_eq_true_iff.mp hv
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast of_decide_eq_true hv
  obtain ⟨al, ah⟩ := ha av
  simpa [Interval.inv, Rat.cast_inv] using
    ⟨inv_anti₀ (hl.trans_le al) ah, inv_anti₀ hl al⟩

theorem Holds.lt (ha : Holds a x) (hb : Holds b y) (h : a.lt b = true) : x < y := by
  simp only [Interval.lt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (ha h.1.1).2.trans_lt
    ((show (a.hi : ℝ) < b.lo by exact_mod_cast h.2).trans_le (hb h.1.2).1)

theorem Holds.le (ha : Holds a x) (hb : Holds b y) (h : a.le b = true) : x ≤ y := by
  simp only [Interval.le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ((ha h.1.1).2.trans (by exact_mod_cast h.2)).trans (hb h.1.2).1

inductive Expr
  | constant (r : ℚ)
  | coord (i : Fin 3)
  | neg (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)

instance : Neg Expr := ⟨Expr.neg⟩
instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Div Expr := ⟨fun a b => a * b.inv⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.constant n⟩

noncomputable def Expr.eval (p : Fin 3 → ℝ) : Expr → ℝ
  | .constant r => r
  | .coord i => p i
  | .neg a => -(a.eval p)
  | .add a b => a.eval p + b.eval p
  | .mul a b => a.eval p * b.eval p
  | .inv a => (a.eval p)⁻¹

def Expr.bound (p : Box) : Expr → Interval
  | .constant r => .point r
  | .coord i => p i
  | .neg a => (a.bound p).neg
  | .add a b => (a.bound p).add (b.bound p)
  | .mul a b => (a.bound p).mul (b.bound p)
  | .inv a => (a.bound p).inv

theorem Expr.sound {p : Box} {v : Fin 3 → ℝ} (hv : ∀ i, Holds (p i) (v i))
    (e : Expr) : Holds (e.bound p) (e.eval v) := by
  induction e with
  | constant _ => exact fun _ => ⟨le_rfl, le_rfl⟩
  | coord i => exact hv i
  | neg _ ih => exact ih.neg
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | inv _ ih => exact ih.inv

inductive Claim
  | lt (a b : Expr)
  | le (a b : Expr)
  | both (p q : Claim)
  | either (p q : Claim)

def Claim.eval (v : Fin 3 → ℝ) : Claim → Prop
  | .lt a b => a.eval v < b.eval v
  | .le a b => a.eval v ≤ b.eval v
  | .both a b => a.eval v ∧ b.eval v
  | .either a b => a.eval v ∨ b.eval v

def inside (b : Box) (v : Fin 3 → ℝ) : Prop :=
  ∀ i, ((b i).lo : ℝ) ≤ v i ∧ v i ≤ ((b i).hi : ℝ)

def middle (b : Box) (i : Fin 3) : ℚ := ((b i).lo + (b i).hi) / 2

def half (b : Box) (i : Fin 3) (upper : Bool) : Box :=
  fun j => if j = i then
    if upper then ⟨middle b i, (b i).hi, true⟩ else ⟨(b i).lo, middle b i, true⟩
    else b j

theorem inside_half {b : Box} {v : Fin 3 → ℝ} (h : inside b v) (i : Fin 3) :
    inside (half b i false) v ∨ inside (half b i true) v := by
  rcases le_total (v i) (middle b i : ℝ) with hlo | hhi
  · left
    intro j
    by_cases he : j = i
    · subst j
      simpa [half] using And.intro (h i).1 hlo
    · simpa [half, he] using h j
  · right
    intro j
    by_cases he : j = i
    · subst j
      simpa [half] using And.intro hhi (h i).2
    · simpa [half, he] using h j

end Chord.RationalBounds
