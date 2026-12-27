module

public import Four.Slices

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace UI4.Path
noncomputable section
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ
variable (U : unitaryGroup d ℂ) (x : d → ℝ) (D : Matrix m d ℂ)

def lift : M →L[ℝ] Mat m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => D * A * Dᴴ
      map_add' := fun _ _ => by simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun _ _ => by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }

def moving (J : M) (t : ℝ) := lift D (clip U x t * J * clip U x t)

def ray (i : d) := (x i)⁻¹ • (D * axis U i * Dᴴ)

def rays (t : ℝ) := ∑ i ∈ active x t, ray U x D i

lemma moving_eq (J : M) (t : ℝ) : moving U x D J t =
    D * clip U x t * J * (D * clip U x t)ᴴ := by
  change D * (clip U x t * J * clip U x t) * Dᴴ = _
  simp only [conjTranspose_mul,clip,spec_adj,Matrix.mul_assoc]

lemma moving_cont (J : M) : Continuous (moving U x D J) :=
  (lift D).continuous.comp (((clip_cont U x).mul continuous_const).mul (clip_cont U x))

variable {U x D}
lemma ray_proj (e : Dᴴ * D = spec U x) {i : d} (hi : x i ≠ 0) :
    Proj (ray U x D i) := by
  have p := axis_proj U i
  refine ⟨by simp [ray,p.adj,Matrix.mul_assoc],?_⟩
  let A := D * axis U i * Dᴴ
  have a : A * A = x i • A := by
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Dᴴ,e,
      Matrix.mul_assoc _ (spec U x),axis_action,Matrix.mul_smul,
      Matrix.mul_assoc,p.sq,Matrix.smul_mul]
  change (x i)⁻¹ • A * (x i)⁻¹ • A = _
  rw [Matrix.smul_mul,Matrix.mul_smul,a,inv_smul_smul₀ hi]
  rfl

lemma ray_trace (e : Dᴴ * D = spec U x) {i : d} (hi : x i ≠ 0) :
    tr (ray U x D i) = 1 := by
  rw [ray,tr_smul,cyc,← Matrix.mul_assoc,e,axis_action,tr_smul,axis_trace,
    mul_one,inv_mul_cancel₀ hi]

lemma ray_times (e : Dᴴ * D = spec U x) {i : d} (hi : x i ≠ 0) :
    ray U x D i * D = D * axis U i := by
  have a : axis U i * spec U x = x i • axis U i := by
    simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,
      (axis_proj U i).adj,spec_adj] using congrArg conjTranspose (axis_action U x i)
  rw [ray,Matrix.smul_mul,Matrix.mul_assoc _ Dᴴ,e,Matrix.mul_assoc,a,Matrix.mul_smul,
    inv_smul_smul₀ hi]

lemma moving_top (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : 0 < t) {i : d} (hi : i ∈ active x t) :
    moving U x D 1 t * ray U x D i = height t • ray U x D i := by
  have g := (above (hx i) ht.le).mp (mem_filter.mp hi).2
  have z := (height_pos ht).trans g
  have f : clip U x t * clip U x t * spec U x * axis U i = height t • axis U i := by
    rw [clip,spec_mul,spec_mul,axis_action,← min_eq_right g.le,← clip_value (hx i) t]
    congr 1
    ring
  have b : moving U x D 1 t * (D * axis U i) = height t • (D * axis U i) := by
    change D * (clip U x t * 1 * clip U x t) * Dᴴ * (D * axis U i) = _
    rw [Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc _ Dᴴ,e,
      Matrix.mul_assoc D,Matrix.mul_assoc D,f,Matrix.mul_smul]
  rw [ray,Matrix.mul_smul,← Matrix.mul_assoc,b,Matrix.smul_mul,smul_comm]

lemma moving_deriv (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : 0 < t) (hne : ∀ i, t ≠ x i ^ 4) (J : Mat d ℂ) :
    HasDerivAt (moving U x D J)
      ((8*t)⁻¹ • (rays U x D t * moving U x D J t + moving U x D J t * rays U x D t)) t := by
  let R := clip U x t
  let V := rays U x D t
  let W := ∑ i ∈ active x t, R * axis U i
  have v : Vᴴ = V := by
    unfold V rays
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i hi => (ray_proj e
      ((height_pos ht).trans ((above (hx i) ht.le).mp (mem_filter.mp hi).2)).ne').adj
  have r : Rᴴ = R := spec_adj ..
  have w : Wᴴ = W := by
    unfold W
    rw [conjTranspose_sum]
    apply sum_congr rfl
    intro i hi
    unfold R clip
    rw [axis_action,conjTranspose_smul,star_trivial,(axis_proj U i).adj]
  have a : V * (D * R) = D * W := by
    unfold V W rays
    rw [Matrix.sum_mul,Matrix.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← Matrix.mul_assoc,ray_times e
      ((height_pos ht).trans ((above (hx i) ht.le).mp (mem_filter.mp hi).2)).ne',
      Matrix.mul_assoc]
    congr 1
    simpa only [conjTranspose_mul,r,(axis_proj U i).adj] using
      (show (R * axis U i)ᴴ = R * axis U i by
        unfold R clip; rw [axis_action,conjTranspose_smul,star_trivial,(axis_proj U i).adj])
  have b : R * Dᴴ * V = W * Dᴴ := by
    simpa only [conjTranspose_mul,v,w,r,Matrix.mul_assoc] using congrArg conjTranspose a
  have f := clip_deriv U x hx ht hne
  have deriv := (lift D).hasFDerivAt.comp_hasDerivAt t
    ((f.fun_mul (hasDerivAt_const t J)).fun_mul f)
  change HasDerivAt (moving U x D J)
    (lift D (((8*t)⁻¹ • W * J + R * 0) * R + R * J * (8*t)⁻¹ • W)) t at deriv
  convert deriv using 1
  change (8*t)⁻¹ • (V * (D * (R * J * R) * Dᴴ) + D * (R * J * R) * Dᴴ * V) =
    D * (((8*t)⁻¹ • W * J + R * 0) * R + R * J * (8*t)⁻¹ • W) * Dᴴ
  simp only [Matrix.mul_zero,add_zero,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_add,Matrix.add_mul,smul_add,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R Dᴴ V,b,← Matrix.mul_assoc D R,← Matrix.mul_assoc V (D*R),a]
  simp only [Matrix.mul_assoc]

end
end UI4.Path
