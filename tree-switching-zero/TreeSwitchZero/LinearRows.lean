module

public import TreeSwitchZero.LinearDet

@[expose] public section


/-! Evaluation and logarithmic derivatives of homogeneous linear forms. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix MvPolynomial Substitution Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

def scalarMap (V : Type) : ℝ →+* RatFun V := inc.comp C

lemma linear_rows {p : Pol V} (hp : p ∈ Lin V ℝ) :
    (∑ j, scalar (unitCoeff p j) * inc (X j)) = inc p ∧
    ∀ j, scalar (unitCoeff p j) * inc (X j) = logDeriv j (inc p) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    constructor
    · simp [unitCoeff,scalar,apply_ite]
    · intro j
      have h := log_X i j
      rw [logarithm] at h
      rw [(div_eq_iff (inc_ne (X_ne_zero _))).mp h]
      by_cases e : i = j
      · simp [e,unitCoeff,scalar]
      · simp [e,unitCoeff,scalar]
  | zero => simp [unitCoeff,scalar]
  | add x y _ _ hx hy =>
    have e (i : V) : scalar (unitCoeff (x+y) i) =
        (scalar (unitCoeff x i) : RatFun V) + scalar (unitCoeff y i) := by
      simp [unitCoeff,scalar]
    constructor
    · simp only [e,add_mul,sum_add_distrib,hx.1,hy.1,map_add]
    · intro j; rw [e,add_mul,hx.2,hy.2,map_add,log_add]
  | smul c x _ hx =>
    have e (i : V) : scalar (unitCoeff (c • x) i) =
        (scalar c : RatFun V) * scalar (unitCoeff x i) := by
      simp [unitCoeff,scalar,smul_eq_C_mul]
    have f : inc (c • x) = scalar c * inc x := by rw [smul_eq_C_mul,map_mul]; rfl
    constructor
    · simp only [e,mul_assoc,← mul_sum,hx.1,f]
    · intro j; rw [e,mul_assoc,hx.2,f,log_product,log_scalar,zero_mul,zero_add]

def shear (J R : Type) [Zero R] [One R] [DecidableEq J] :
    Matrix (Unit ⊕ J) (Unit ⊕ J) R :=
  fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1

lemma shear_det (J R : Type) [Fintype J] [DecidableEq J] [CommRing R] :
    (shear J R).det = 1 := by rw [shear,det_fromBlocks_zero₁₂,det_one,det_one,one_mul]

def weighted (r : V) (p : Slot r → Pol V) :=
  (scalarMap V).mapMatrix (linMatrix r p) * diagonal (fun j => inc (X (column r j)))

theorem weighted_det (r : V) (p : Slot r → Pol V) :
    (weighted r p).det = scalar (linDet r p) * inc (∏ j : V, X j) := by
  rw [weighted,det_mul,det_diagonal,← RingHom.map_det,map_prod]
  have e : (∏ j : Slot r, inc (X (column r j))) = ∏ j : V, inc (X j) :=
    Fintype.prod_equiv (columnEquiv r) _ _ fun _ => rfl
  rw [e]
  rfl

end
end TreeSwitchZero.Residue.Forms
