module

public import TreeSwitchZero.FormsCoordinates
public import TreeSwitchZero.GeometryNumerator

@[expose] public section


/-! Matching the logarithmic symbol with the denominator-free relations
in the deletion–contraction proof of Wu–Yang (10). The choice of dual
directions for the Koszul maps does not affect the vanishing test. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Substitution
noncomputable section
variable {J ι V : Type} [DecidableEq V]
  {e : J → V} {s : Finset ι} {a : ι → Pol V} {q : Pol V}

lemma log_point (p : Pol V) (r : ℝ) (j : V) :
    logarithm (inc p) j * inc (r • p) = deriv j (inc (r • p)) := by
  have hr : inc (r • p) = scalar r * inc p := by
    rw [smul_eq_C_mul, map_mul]; rfl
  rw [hr]
  change _ = logDeriv j _
  rw [log_product, log_scalar, zero_mul, zero_add, mul_left_comm]
  by_cases h : inc p = 0
  · simp [h]
  rw [logarithm, div_mul_cancel₀ _ h]

lemma critical (j : J) {y : ι → ℝ} (hy : y ∈ relations ℝ s a q) :
    eval (inc ∘ point a y) (symbol e s (twist a q) j) = 0 := by
  obtain ⟨t,ht⟩ := hy
  have hp (i : ι) : (inc ∘ point a y) i = inc (y i • a i) := by
    rw [Function.comp_apply, point, Algebra.smul_def, mul_comm]
  rw [symbol_eq, map_sum]
  simp only [map_mul, eval_C, eval_X, hp, twist, Pi.sub_apply, sub_mul,
    log_point, sum_sub_distrib, ← map_sum, ← mul_sum, ht]
  rw [sub_self]

variable [Fintype J]

theorem vanish (c : Coordinates (symbol e s (twist a q)))
    (H : MvPolynomial ι (Pol V)) (h : c.sub univ (MvPolynomial.map inc H) = 0) :
    Vanishes a (relations ℝ s a q) H := by
  intro y hy
  obtain ⟨u,hu⟩ := c.kernel _ _ h
  apply IsFractionRing.injective (Pol V) (RatFun V)
  change inc (eval _ _) = inc 0
  rw [eval₂_comp, eval₂_eq_eval_map, hu, map_sum, map_zero]
  exact sum_eq_zero fun j _ => by rw [map_mul, critical j hy, zero_mul]

variable [Fintype V] [DecidableEq ι] [Fintype ι]

theorem numerator_zero (ha : ∀ i, a i ∈ Lin V ℝ) (hq : Generic (Lin V ℝ) univ a q)
    (c : Coordinates (symbol e univ (twist a q)))
    (H : MvPolynomial ι (Pol V)) (hH : ∀ k, H.coeff k ∈ numerators univ a)
    (h : c.sub univ (MvPolynomial.map inc H) = 0) : H = 0 :=
  injective_numerator (fun i _ => ha i) hq (fun k => ⟨hH k, fun _ _ _ => mem_univ _⟩)
    (vanish c H h)

def chart (ha : ∀ i, a i ∈ Lin V ℝ) (hq : Generic (Lin V ℝ) univ a q)
    (c : Coordinates (symbol e univ (twist a q)))
    {p : Pol V} (hp : p ∈ numerators univ a) (hn : p ≠ 0) : Chart e univ (twist a q) where
  closed := twist_closed _ _
  coord := c
  faithful := by
    intro f hf
    let H := C p * MvPolynomial.map (algebraMap ℝ (Pol V)) f
    have hc (k : ι →₀ ℕ) : H.coeff k = f.coeff k • p := by
      unfold H
      rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]
    have hm : MvPolynomial.map inc H = C (inc p) * extend f := by
      unfold H extend
      rw [map_mul, map_C, MvPolynomial.map_map, IsScalarTower.algebraMap_eq ℝ (Pol V) (RatFun V)]
    have hz : H = 0 := numerator_zero ha hq c H
      (fun k => by rw [hc]; exact (numerators univ a).smul_mem _ hp)
      (by rw [hm, map_mul, hf, mul_zero])
    ext k
    have hh := hc k
    rw [hz] at hh
    exact (smul_eq_zero.mp (show f.coeff k • p = 0 from hh.symm)).resolve_right hn

end
end TreeSwitchZero.Residue.Forms
