module

public import Four.Path

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace UI4.Path
noncomputable section
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
local notation "M" => Mat d ℂ
variable (U : unitaryGroup d ℂ) (x : d → ℝ)

def axis (i : d) := spec U (fun j => if i = j then 1 else 0)

lemma axis_proj (i : d) : Proj (axis U i) := by
  refine ⟨spec_adj ..,?_⟩
  unfold axis
  rw [spec_mul]
  congr 1
  funext j
  split <;> simp

lemma axis_trace (i : d) : tr (axis U i) = 1 := by simp [axis,tr_spec]

lemma axis_action (i : d) : spec U x * axis U i = x i • axis U i := by
  unfold axis
  rw [spec_mul]
  have h : ∀ f : d → ℝ, x i • spec U f = spec U (fun j => x i * f j) := by
    intro f
    rw [← Matrix.one_mul (spec U f),← Matrix.smul_mul,← Three.spec_const,spec_mul]
  rw [h]
  congr 1; funext j; split <;> simp_all

lemma spec_sum (f : d → ℝ) : spec U f = ∑ i, f i • axis U i := by
  unfold axis spec
  have de : (diagR f : M) = ∑ i, f i • (diagR (fun j => if i = j then 1 else 0) : M) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.sum_apply,diagR,RCLike.real_smul_eq_coe_mul,apply_ite (Complex.ofReal)]
    · simp [Matrix.sum_apply,diagR,diagonal_apply_ne _ h]
  rw [de,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

def clip (t : ℝ) := spec U (fun i => ratio (x i) t)
def active (t : ℝ) := univ.filter fun i => t < x i ^ 4

lemma clip_cont : Continuous (clip U x) := by
  simp_rw [show clip U x = fun t => ∑ i, ratio (x i) t • axis U i from
    funext fun _ => spec_sum U _]
  exact continuous_finsetSum _ fun i _ => (ratio_cont _).smul continuous_const

lemma clip_deriv (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) (hne : ∀ i, t ≠ x i ^ 4) :
    HasDerivAt (clip U x)
      ((8*t)⁻¹ • ∑ i ∈ active x t, clip U x t * axis U i) t := by
  have a := HasDerivAt.fun_sum (u := univ) (A := fun i s => ratio (x i) s • axis U i)
    (fun i _ => (ratio_deriv (hx i) ht (hne i)).smul_const (axis U i))
  rw [show clip U x = fun t => ∑ i, ratio (x i) t • axis U i from funext fun _ => spec_sum U _]
  convert a using 1
  simp only [active,sum_filter,Finset.smul_sum,smul_ite,smul_zero,ite_smul,zero_smul]
  exact sum_congr rfl fun i _ => by
    rw [← spec_sum U (fun i => ratio (x i) t),axis_action,smul_smul]

lemma clip_end {b : ℝ} (hx : ∀ i, 0 ≤ x i) (hb : 0 ≤ b) (cap : ∀ i, x i^4 ≤ b) :
    clip U x b = 1 := by
  have r (i) := ratio_low (hx i) (le_of_not_gt (mt (above (hx i) hb).mpr (not_lt.mpr (cap i))))
  simp only [clip,r,Three.spec_const,one_smul]

lemma clip_size (hx : ∀ i, 0 ≤ x i) {D : Matrix m d ℂ} (e : Dᴴ * D = spec U x) (t : ℝ) :
    (D * clip U x t)ᴴ * (D * clip U x t) = spec U (fun i => min (x i) (height t)) := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Dᴴ,e,clip,spec_adj,spec_mul,spec_mul]
  exact congrArg _ (funext fun i => clip_value (hx i) t)

end
end UI4.Path
