module

public import TreeSwitchZero.FormsBridge
public import TreeSwitchZero.UniqueOrder

@[expose] public section


/-! Wu–Yang Lemma 3.4 and §4.1–2. Clearing a denominator in the parameters
and then removing it by degree descent, for the actual polynomial twist.
Only the scalar case of (10) is needed to remove the denominator. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

def extend : MvPolynomial ι ℝ →+* MvPolynomial ι (RatFun V) :=
  MvPolynomial.map (algebraMap ℝ (RatFun V))

lemma rep_term (a : ι →₀ ℕ) (r : ℝ) (x : Poly ι (RatFun V)) :
    rep (term a r x) = extend (monomial a r) * rep x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add b y x _ _ ih =>
    rw [map_add, map_add, ih, map_add, mul_add, term_single, rep_single,
      rep_single, extend, map_monomial, monomial_mul_monomial, Algebra.smul_def]

lemma rep_multiplier (q : Poly ι ℝ) (S : Finset (ι →₀ ℕ)) (x : Poly ι (RatFun V)) :
    rep (multiply q S x) = extend (∑ a ∈ S, monomial a (q a)) * rep x := by
  rw [multiply_apply, map_sum, map_sum, sum_mul]
  exact sum_congr rfl fun a _ => rep_term _ _ _

def leading (q : Poly ι ℝ) : MvPolynomial ι ℝ :=
  ∑ a ∈ q.support.filter (fun a => Finsupp.degree a = maxDegree q), monomial a (q a)

lemma leading_ne {q : Poly ι ℝ} (hq : q ≠ 0) : leading q ≠ 0 := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup q.support
    (Finsupp.support_nonempty_iff.mpr hq) Finsupp.degree
  have hm : a ∈ q.support.filter (fun b => Finsupp.degree b = maxDegree q) :=
    mem_filter.mpr ⟨ha, he.symm⟩
  intro hz
  have hc := congrArg (fun p : MvPolynomial ι ℝ => p.coeff a) hz
  simp [leading, coeff_monomial, hm, Finsupp.mem_support_iff.mp ha] at hc

lemma rep_all (q : Poly ι ℝ) : ∑ a ∈ q.support, monomial a (q a) = rep q := by
  classical
  ext b
  rw [coeff_sum]
  change _ = q b
  simp only [coeff_monomial, sum_ite_eq']
  split
  · rfl
  next h => exact (Finsupp.notMem_support_iff.mp h).symm

variable [DecidableEq V] [Fintype J] (e : J → V) (s : Finset ι) (w : ι → Vector V)

structure Chart where
  closed : ∀ i, Closed (w i)
  coord : Coordinates (symbol e s w)
  faithful : ∀ p : MvPolynomial ι ℝ, coord.sub univ (extend p) = 0 → p = 0

namespace Chart
variable {e s w} (g : Chart e s w)
include g

lemma cancel {q : Poly ι ℝ} (hq : q ≠ 0) (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : (upper e s w).w x = (clear e s w q).top y) :
    ∃ z, (upper e s w).w z = y := by
  apply exact_upper _ _ _ g.coord
  have hz := kill_upper _ _ _ g.coord x
  rw [h] at hz
  change g.coord.sub univ (rep (multiply q
    (q.support.filter (fun a => Finsupp.degree a = maxDegree q)) y)) = 0 at hz
  rw [rep_multiplier, map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left fun h => leading_ne hq (g.faithful (leading q) h)

omit g in
lemma cleared {q : MvPolynomial ι ℝ} (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : rep ((upper e s w).D x) = extend q * rep y) :
    (upper e s w).D x = (clear e s w (rep.symm q)).target y := by
  apply rep.injective
  change _ = rep (multiply (rep.symm q) (rep.symm q).support y)
  rw [rep_multiplier, rep_all, AddEquiv.apply_symm_apply, h]

theorem remove {q : MvPolynomial ι ℝ} (hq : q ≠ 0)
    (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : rep ((upper e s w).D x) = extend q * rep y) :
    ∃ z, (upper e s w).D z = y := by
  obtain ⟨n, hn⟩ := (grading ι (RatFun V)).finite y
  have hy : (grading ι (RatFun V)).Below (n+1) y := fun i hi => hn i (by omega)
  obtain ⟨z, _, hz⟩ := polynomial_primitive (lower e s w) (upper e s w)
    (clear e s w (rep.symm q)) (complex e s w g.closed)
    (exact_lower e s w g.coord) (g.cancel (by simpa using hq)) hy (cleared y x h)
  exact ⟨z,hz⟩

theorem compare {q : MvPolynomial ι ℝ} (hq : q ≠ 0)
    (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : rep ((upper e s w).D x) = extend q * rep y)
    (inj : ∀ n, g.coord.sub univ (rep (part n y)) = 0 → part n y = 0) : y = 0 := by
  refine no_exact_difference (lower e s w) (upper e s w) (clear e s w (rep.symm q))
    (complex e s w g.closed) (exact_lower e s w g.coord)
    (g.cancel (by simpa using hq)) (fun f => g.coord.sub univ (rep f) = 0 → f = 0)
    (fun z hz => hz (kill_upper _ _ _ g.coord z)) inj (cleared y x h)

theorem evaluate {q : MvPolynomial ι ℝ} (hq : q ≠ 0)
    (y : Poly ι (RatFun V)) (x : Poly ι (Vec J V))
    (h : rep ((upper e s w).D x) = extend q * rep y)
    {δ : ℝ} (hδ : δ ≠ 0) {f : RatFun V} (hs : origin y = δ • f) :
    ∃ u : Vec J V, f = div e u := by
  obtain ⟨z,hz⟩ := g.remove hq y x h
  refine ⟨δ⁻¹ • origin z, ?_⟩
  rw [div_smul, ← specialize e s w, hz, hs, inv_smul_smul₀ hδ]

end Chart

/-- Push a primitive from a projective chart to the full list of variables. -/
lemma project [Fintype V] (x : Vec J V) :
    ∃ u : Vector V, div e x = ∑ i, logDeriv i (u i) := by
  refine ⟨fun i => ∑ j, if e j = i then x j else 0, ?_⟩
  change (∑ j, logDeriv (e j) (x j)) =
    ∑ i, deriv i (∑ j, if e j = i then x j else 0)
  simp only [map_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [apply_ite (deriv _)]; rfl

end
end TreeSwitchZero.Residue.Forms
