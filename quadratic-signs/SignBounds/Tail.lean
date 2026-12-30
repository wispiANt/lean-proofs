module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic part of the closed-tail certificate. The unit is 1/D. The square
roots in the source algorithm are eliminated by checking polynomial inequalities
in natural numbers. All scaled scalar quantities are real, including the cell
probabilities. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail

def D : ℕ := 24000000

theorem Dpos : (0:ℝ) < D := by norm_num [D]

def lam (q : ℝ) : ℝ :=
  if 2*q ≤ D then 3*D/2-2*q else
    (7*D/2-2*q-√((7*D/2-2*q)^2-8*D*(D-q)))/2

def mass (x d : ℝ) : ℝ := (√(x*(D-d)) + √((D-x)*d))^2 / D

def testLam (q m : ℕ) : Bool :=
  (decide (2*q ≤ D) && decide (2*m + 4*q ≤ 3*D)) ||
  (decide (2*m ≤ D) && decide (7*D*m + 4*D*q ≤ 4*D*D + 2*m*m + 4*m*q))

theorem lam_lower {q m : ℕ} (h : testLam q m) {p : ℝ} (hp : p ≤ D) (hb : p ≤ q) :
    (m : ℝ) ≤ lam p := by
  simp only [testLam, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have hq : 2*(q:ℝ) ≤ D := by exact_mod_cast h1
    have hm : 2*(m:ℝ)+4*q ≤ 3*D := by exact_mod_cast h2
    simp only [lam, show 2*p ≤ D by linarith, ite_true]
    linarith
  · have hm : 2*(m:ℝ) ≤ D := by exact_mod_cast h1
    have hq : 7*(D:ℝ)*m + 4*D*q ≤ 4*D*D + 2*m*m + 4*m*q := by exact_mod_cast h2
    unfold lam
    split
    · linarith
    · have hs : √((7*D/2-2*p)^2-8*D*(D-p)) ≤ 7*D/2-2*p-2*m := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · linarith [Dpos]
        · nlinarith [mul_nonneg (show (0:ℝ) ≤ D-m by linarith [Dpos]) (sub_nonneg.mpr hb)]
      linarith

def testMass (x d r : ℕ) : Bool :=
  decide (x+d ≤ r) && decide (r ≤ D) &&
    decide (4*x*d*(D-r) ≤ D*(r-x-d)^2)

theorem mass_upper {a b r : ℕ} (h : testMass a b r)
    {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hxa : x ≤ a) (hdb : d ≤ b) :
    mass x d ≤ (r:ℝ) := by
  simp only [testMass, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hab : (a:ℝ)+b ≤ r := by exact_mod_cast h1
  have hr : (r:ℝ) ≤ D := by exact_mod_cast h2
  have h4 : 4*(a:ℝ)*b*(D-r) ≤ D*(r-a-b)^2 := by
    rw [← Nat.cast_sub h2, ← Nat.cast_sub (show a ≤ r by omega),
      ← Nat.cast_sub (show b ≤ r-a by omega)]
    exact_mod_cast h3
  have h5 : 4*x*d*(D-r) ≤ D*(r-x-d)^2 := by
    refine le_trans ?_ (h4.trans ?_)
    · gcongr
    · gcongr
      linarith
  have hx' : 0 ≤ D-x := by linarith
  have hd' : 0 ≤ D-d := by linarith
  have hx0 := mul_nonneg hx hd'
  have hd0 := mul_nonneg hx' hd
  have h6 : 2*√(x*(D-d))*√((D-x)*d) ≤ D*(r-x-d)+2*x*d := by
    rw [mul_assoc, ← Real.sqrt_mul hx0, ← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),
        ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg (mul_nonneg Dpos.le (by linarith)) (by positivity)
    · rw [Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left h5 Dpos.le]
  unfold mass
  apply (div_le_iff₀ Dpos).mpr
  rw [add_sq, Real.sq_sqrt hx0, Real.sq_sqrt hd0]
  linarith

/-- Bounds extracted from the two-cell comparisons (B), and from (D)
for every enlarged mean. The variables are all rescaled by D. -/
structure State where
  d : ℝ
  x : ℝ
  y : ℝ
  s : ℝ
  t : ℝ
  μ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  hd : 0 ≤ d
  hd' : d ≤ 3600000
  hx : 3000000 ≤ x
  hx' : x ≤ 15562500
  hy : 0 ≤ y
  hy' : y ≤ 12000000
  hs : 0 ≤ s
  ht : 0 ≤ t
  hst : s+4*t ≤ 2*D
  hm : 0 ≤ μ
  hm' : 16*(μ+x)+15*b ≤ 16*D
  ha : a ≤ D
  hb : b ≤ D
  hc : c ≤ D
  he : e ≤ D
  hb0 : 0 ≤ b
  ha' : 15*a ≤ 16*x
  hb' : b ≤ a
  hb'' : 15*b ≤ 16*(D-x)
  hc' : 15*c ≤ 32*y
  he' : e ≤ c
  he'' : 15*e + 270000000 ≤ 32*(D-y)
  four : mass x d * lam a + (D-mass x d)*lam b ≤ D*s
  five : mass y d * lam c + (D-mass y d)*lam e ≤ D*(s-t)
  variance : ∀ v : ℝ, 10800000-3*d ≤ v → v < s →
    (s-v)^2*(D-d) ≤ d*v*(s+4*t-v) ∧
    D*(s-v)^2*(D-d) ≤ d*(D*v*(s+t-v)+4*t*(s+4*t)*μ)

theorem mass_nonneg (x d : ℝ) : 0 ≤ mass x d := div_nonneg (sq_nonneg _) Dpos.le

theorem weighted_bound {x d a b s : ℝ} {m n r : ℕ}
    (h : mass x d * lam a + (D-mass x d)*lam b ≤ D*s)
    (hm : (m:ℝ) ≤ lam a) (hn : (n:ℝ) ≤ lam b) (hmn : m ≤ n)
    (hr : mass x d ≤ (r:ℝ)) (hr' : r ≤ D) :
    (m:ℝ)*r + n*(D-r) ≤ D*s := by
  have hrd : (r:ℝ) ≤ D := by exact_mod_cast hr'
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  linarith only [h, mul_le_mul_of_nonneg_right hm (mass_nonneg x d),
    mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (hr.trans hrd)),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hmn')]

def Five (dh f lo hi : ℕ) : Prop :=
  ∀ P : State, P.d ≤ dh → lo ≤ P.y → P.y ≤ hi → (f:ℝ) ≤ P.s-P.t

theorem five_split {dh f lo hi : ℕ} (mid : ℕ) (h1 : Five dh f lo mid)
    (h2 : Five dh f mid hi) : Five dh f lo hi := by
  intro P hd hl hh
  rcases le_total P.y (mid:ℝ) with h | h
  · exact h1 P hd hl h
  · exact h2 P hd h hh

def checkFive (dh f lo hi q p m n r : ℕ) : Bool :=
  (decide (D ≤ q) || decide (32*hi ≤ 15*q)) &&
  (decide (q ≤ p) || decide (32*D ≤ 15*p+32*lo+270000000)) &&
  testLam q m && testLam p n && testMass hi dh r &&
  decide (m ≤ n) && decide (f*D ≤ m*r+n*(D-r))

theorem five_leaf {dh f lo hi : ℕ} (q p m n r : ℕ)
    (h : checkFive dh f lo hi q p m n r) : Five dh f lo hi := by
  simp only [checkFive, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hq,hp⟩,hm⟩,hn⟩,hr⟩,hmn⟩,hf⟩ := h
  intro P hd hl hh
  have hc : P.c ≤ q := by
    rcases hq with hq|hq
    · exact P.hc.trans (by exact_mod_cast hq)
    · have : 32*(hi:ℝ) ≤ 15*q := by exact_mod_cast hq
      linarith [P.hc']
  have he : P.e ≤ p := by
    rcases hp with hp|hp
    · exact (P.he'.trans hc).trans (by exact_mod_cast hp)
    · have : 32*(D:ℝ) ≤ 15*p+32*lo+270000000 := by exact_mod_cast hp
      linarith [P.he'']
  have hr' : r ≤ D := by
    simp only [testMass, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1.2
  have hc' := weighted_bound P.five (lam_lower hm P.hc hc) (lam_lower hn P.he he)
    hmn (mass_upper hr P.hy P.hd hh hd) hr'
  have hf' : (f:ℝ)*D ≤ m*r+n*(D-r) := by
    rw [← Nat.cast_sub hr']
    exact_mod_cast hf
  exact le_of_mul_le_mul_right (by linarith only [hc',hf']) Dpos

end QuadraticSigns.Tail
