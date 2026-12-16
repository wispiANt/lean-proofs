module

public import Zhao.Core
public import Zhao.Scalar

@[expose] public section

/-! Synthesis maps, the projected Gram matrix and the exact loss identity. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

def vec (K : Type) [RCLike K] (q : Fin n → ℝ) : V K n :=
  ∑ i, (q i : K) • basis K n i

lemma vec_inner (q : Fin n → ℝ) (i : Fin n) :
    ⟪vec K q,basis K n i⟫_K = (q i : K) := by
  simp only [vec, sum_inner, inner_smul_left, conj_ofReal, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

lemma vec_sq (q : Fin n → ℝ) : ‖vec K q‖^2 = ∑ i, q i ^ 2 := by
  rw [← (basis K n).sum_sq_norm_inner_left]
  simp only [vec_inner, norm_ofReal, sq_abs]

def synth (a : Fin n → V K d) := ∑ i, rankOne K (a i) (basis K n i)

@[simp] lemma synth_apply (a : Fin n → V K d) (i : Fin n) : synth a (basis K n i) = a i := by
  simp [-EuclideanSpace.basisFun_apply, synth, rankOne_apply, OrthonormalBasis.inner_eq_ite, ite_smul]

lemma adj_sq (F : V K n →L[K] V K d) (x : V K d) :
    ‖adjoint F x‖^2 = ∑ i, ‖⟪F (basis K n i),x⟫_K‖^2 := by
  rw [← (basis K n).sum_sq_norm_inner_right]
  simp only [adjoint_inner_right]

lemma dual_le (F : V K n →L[K] V K d) (h : ∀ y, ‖adjoint F y‖ ≤ ‖y‖)
    (x : V K n) : ‖F x‖ ≤ ‖x‖ := by
  have h1 := (adjoint F).opNorm_le_bound (M := 1) zero_le_one (by simpa)
  rw [LinearIsometryEquiv.norm_map] at h1
  simpa using (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

def energy (W : V K n →L[K] V K d) := ∑ i, ‖W (basis K n i)‖^2

lemma energy_flip (W : V K n →L[K] V K d) : energy (adjoint W) = energy W := by
  unfold energy
  simp_rw [adj_sq]
  rw [sum_comm]
  simp_rw [OrthonormalBasis.sum_sq_norm_inner_left]

lemma energy_perp (G : Op K n) {e : V K n} (he : ‖e‖ = 1) :
    energy (G.comp (perp e)) = energy G - ‖G e‖^2 := by
  rw [← energy_flip, ← energy_flip G, adjoint_comp]
  have h : adjoint (perp e) = perp e := by
    ext x : 1
    apply ext_inner_left K
    intro y
    rw [adjoint_inner_right, perp_sym]
  rw [h]
  unfold energy
  simp only [comp_apply, perp_sq he, sum_sub_distrib, adjoint_inner_right,
    OrthonormalBasis.sum_sq_norm_inner_left]

lemma energy_le (G : Op K n) (x : V K n) : ‖G x‖^2 ≤ energy G * ‖x‖^2 := by
  rw [← energy_flip, ← (basis K n).sum_sq_norm_inner_right (G x)]
  unfold energy
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← adjoint_inner_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

structure Frame (A : Fin n → Op K d) (v : V K d) where
  data : Data A
  unit : ‖v‖ = 1
  q : Fin n → ℝ
  a : Fin n → V K d
  nonneg : ∀ i, 0 ≤ q i
  av : ∀ i, ⟪a i,v⟫_K = (q i : K)
  act : ∀ i, A i v = (q i : K) • a i
  minor : ∀ i x, ‖⟪a i,x⟫_K‖^2 ≤ re ⟪x,A i x⟫_K

variable {A : Fin n → Op K d} {v : V K d}
lemma frame_exists (ha : Data A) (hv : ‖v‖ = 1) : Nonempty (Frame A v) := by
  choose q a hp hq he hm using fun i => column (ha.pos i) v
  exact ⟨ha, hv, q, a, hp, hq, he, hm⟩

namespace Frame
variable (f : Frame A v)

def F := synth f.a
def W := (perp v).comp f.F

lemma dual (y : V K d) : ‖adjoint f.F y‖ ≤ ‖y‖ := by
  apply norm_from_sq _ (norm_nonneg _)
  rw [adj_sq]
  simpa only [F, synth_apply] using (sum_le_sum (s := univ) fun i _ => f.minor i y).trans (f.data.total y)

lemma con (x : V K n) : ‖f.F x‖ ≤ ‖x‖ := dual_le _ f.dual x

lemma wcon (x : V K n) : ‖f.W x‖ ≤ ‖x‖ :=
  (perp_le f.unit _).trans (f.con x)

lemma anorm (i) : ‖f.a i‖ ≤ 1 := by
  simpa only [F, synth_apply, OrthonormalBasis.norm_eq_one] using f.con (basis K n i)

lemma qs : ∑ i, f.q i ^ 2 ≤ 1 := by
  have h := (sum_le_sum (s := univ) fun i _ => f.minor i v).trans (f.data.total v)
  simpa [f.av, norm_ofReal, f.unit] using h

lemma wdual (x : V K d) : ‖adjoint f.W x‖^2 ≤ ‖x‖^2 - ‖⟪v,x⟫_K‖^2 := by
  rw [← perp_sq f.unit, W, adjoint_comp, comp_apply]
  have h : adjoint (perp v) x = perp v x := by
    apply ext_inner_left K
    intro y
    rw [adjoint_inner_right, perp_sym]
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (f.dual _) _

lemma trace : energy f.W ≤ (d:ℝ)-1 := by
  rw [← energy_flip]
  have h := sum_le_sum (s := univ) fun i _ => f.wdual (basis K d i)
  simpa [-EuclideanSpace.basisFun_apply, energy, sum_sub_distrib, OrthonormalBasis.sum_sq_norm_inner_left, f.unit] using h

def B : Arr n := fun i j => re ⟪f.W (basis K n i), f.W (basis K n j)⟫_K

lemma bb : pair f.B f.B ≤ (d:ℝ)-1 := by
  apply le_trans _ f.trace
  refine sum_le_sum fun i _ => ?_
  let x := f.W (basis K n i)
  calc
    _ ≤ ‖adjoint f.W x‖^2 := by
      rw [adj_sq]
      refine sum_le_sum fun j _ => ?_
      rw [← sq, norm_inner_symm]
      simpa [B, x] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_re_le_norm ⟪x, f.W (basis K n j)⟫_K) 2
    _ ≤ _ := (f.wdual x).trans (sub_le_self _ (sq_nonneg _))

lemma test (p : Fin n → ℝ) : pair (outer p) f.B = ‖f.W (vec K p)‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := K)]
  simp only [pair, outer, vec, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, conj_ofReal, re_ofReal_mul, B, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma wloss : loss A v = pair (J f.q) f.B - pair (J f.q) (J f.q) := by
  have hq (i) : ⟪v, A i v⟫_K = ((f.q i ^ 2 : ℝ) : K) := by
    rw [f.act, inner_smul_right, ← inner_conj_symm, f.av, conj_ofReal, ofReal_pow, sq]
  have hi (i) : ‖A i v‖^2 = f.q i ^ 2 * f.B i i + (f.q i ^ 2)^2 := by
    have h := perp_sq f.unit (A i v)
    rw [hq, norm_ofReal, sq_abs, f.act, map_smul, norm_smul, norm_ofReal, mul_pow, sq_abs] at h
    simp only [B, W, comp_apply, F, synth_apply, inner_self_eq_norm_sq]
    rw [f.act]
    linarith
  have ht : ‖∑ i, A i v‖^2 = ‖f.W (vec K f.q)‖^2 + (∑ i, f.q i ^ 2)^2 := by
    have h := perp_sq f.unit (∑ i, A i v)
    simp only [inner_sum, hq, ← ofReal_sum, norm_ofReal, sq_abs] at h
    have e : f.F (vec K f.q) = ∑ i, A i v := by simp only [F, vec, map_sum, map_smul, synth_apply, f.act]
    rw [W, comp_apply, e]
    linarith
  unfold loss
  rw [ht, jp, f.test, jj]
  simp_rw [hi, sum_add_distrib]
  ring

end Frame

end Zhao
