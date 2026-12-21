module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A finite substitute for iterated Laurent expansion in Wu–Yang Lemma 2.3.
Choose a positive gap between the lightest monomial of a denominator and
its other terms. Repeated differences of squares increase that gap. -/
namespace TreeSwitchZero.Residue
open MvPolynomial Finset
variable {V : Type} [DecidableEq V]
abbrev Exp (V : Type) := V →₀ ℕ
abbrev Pol (V : Type) := MvPolynomial V ℝ

theorem separate [Fintype V] (s : Finset (Exp V)) :
    ∃ w : Exp V →+ ℕ, ∀ a ∈ s, ∀ b ∈ s, w a = w b → a = b := by
  suffices ∀ t : Finset V, ∃ w : Exp V →+ ℕ,
      ∀ a ∈ s, ∀ b ∈ s, w a = w b → ∀ i ∈ t, a i = b i by
    obtain ⟨w, hw⟩ := this univ
    exact ⟨w, fun a ha b hb h => Finsupp.ext fun i => hw a ha b hb h i (mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨w, hw⟩ := ih
    let n := s.sup fun a => a i
    refine ⟨(n+1) • w + Finsupp.applyAddHom i, ?_⟩
    intro a ha b hb h j hj
    change (n+1) • w a + a i = (n+1) • w b + b i at h
    simp only [smul_eq_mul] at h
    have ha' : a i < n+1 := Nat.lt_succ_of_le (le_sup (f := fun a => a i) ha)
    have hb' : b i < n+1 := Nat.lt_succ_of_le (le_sup (f := fun a => a i) hb)
    have eq := congrArg (fun z => z % (n+1)) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at eq
    rcases mem_insert.mp hj with rfl | hj
    · exact eq
    · exact hw a ha b hb (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
        (Nat.add_right_cancel (h.trans (by rw [eq])))) j hj

variable (w : Exp V →+ ℕ)

/-- All terms below a given weight vanish. -/
def Above (p : Pol V) (n : ℕ) := ∀ a, w a < n → p.coeff a = 0

omit [DecidableEq V] in
lemma above_zero (p : Pol V) : Above w p 0 := fun _ h => (Nat.not_lt_zero _ h).elim

lemma Above.mul {p q : Pol V} {m n : ℕ} (hp : Above w p m) (hq : Above w q n) :
    Above w (p*q) (m+n) := by
  intro a ha
  rw [coeff_mul]
  apply sum_eq_zero
  intro b hb
  rw [← mem_antidiagonal.mp hb, map_add] at ha
  by_cases h : w b.1 < m
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

omit [DecidableEq V] in
lemma Above.sub {p q : Pol V} {n : ℕ} (hp : Above w p n) (hq : Above w q n) :
    Above w (p-q) n := by
  intro a ha
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp _ ha, hq _ ha, sub_self]

lemma above_mono (a : Exp V) (x : ℝ) : Above w (monomial a x) (w a) := by
  intro b hb
  rw [coeff_monomial, ite_eq_right (fun h => by subst b; omega)]

theorem initial [Fintype V] (Q : Pol V) (hq : Q ≠ 0) :
    ∃ (w : Exp V →+ ℕ) (a : Exp V) (x : ℝ) (R : Pol V),
      x ≠ 0 ∧ Q = monomial a x + R ∧ Above w R (w a + 1) := by
  obtain ⟨w, hw⟩ := separate Q.support
  obtain ⟨a, ha, hmin⟩ := exists_min_image Q.support w (by
    by_contra h
    exact hq (by ext b; by_contra hb; exact h ⟨b, mem_support_iff.mpr (by simpa using hb)⟩))
  refine ⟨w,a,Q.coeff a,Q - monomial a (Q.coeff a),mem_support_iff.mp ha,
    by abel, ?_⟩
  intro b hb
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial]
  split
  · subst b; exact sub_self _
  next ne =>
    rw [sub_zero]
    by_contra hn
    have hm := mem_support_iff.mpr hn
    exact ne (hw a ha b hm (Nat.le_antisymm (hmin b hm) (by omega)))

omit [DecidableEq V] in
lemma Above.weaken {p : Pol V} {m n : ℕ} (hp : Above w p m) (h : n ≤ m) :
    Above w p n := fun a ha => hp a (lt_of_lt_of_le ha h)

/-- Multiplication by M−R turns M+R into M²−R². The multiplier itself
must stay sufficiently far from the target coefficient. -/
theorem widen (a : Exp V) (x : ℝ) (R : Pol V) (hx : x ≠ 0)
    (hr : Above w R (w a + 1)) (n : ℕ) :
    ∃ (b : Exp V) (y : ℝ) (T U : Pol V), y ≠ 0 ∧
      (monomial a x + R) * U = monomial b y + T ∧
      Above w T (w b + n + 1) ∧ Above w U (w b - w a) := by
  induction n with
  | zero => exact ⟨a,x,R,1,hx,by rw [mul_one],hr,by rw [Nat.sub_self]; exact above_zero w _⟩
  | succ n ih =>
    obtain ⟨b,y,T,U,hy,he,ht,hu⟩ := ih
    refine ⟨b+b,y*y,0 - T*T,U * (monomial b y - T),mul_ne_zero hy hy,?_,?_,?_⟩
    · rw [← mul_assoc, he, ← monomial_mul_monomial]
      ring
    · rw [map_add]
      exact Above.sub w (fun _ _ => rfl) (Above.weaken w (Above.mul w ht ht) (by omega))
    · rw [map_add]
      have low := Above.sub w (above_mono w b y) (Above.weaken w ht (by omega))
      exact Above.weaken w (Above.mul w hu low) (by omega)

end TreeSwitchZero.Residue
