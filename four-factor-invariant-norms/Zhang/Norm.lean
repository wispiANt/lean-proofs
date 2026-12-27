module

public import Zhang.Bounds
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
set_option linter.unusedSectionVars false
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M A B C D : Mat n K} {r t : ℝ}

lemma Root.gap (h : Root r) : c < f r := by
  have a : 0 < (2*r-1)*(4/5)+r*(3*r-2) :=
    add_pos (mul_pos (by linarith [h.lo]) (by norm_num))
      (mul_pos (by linarith [h.lo]) (by linarith [h.lo]))
  have e : f r - f (4/5) = (4/5-r)^2*((2*r-1)*(4/5)+r*(3*r-2)) +
      (4/5)^2*(4/5-r)^2 := by
    unfold f
    linear_combination (4/5-r)*h.eq
  exact lt_of_lt_of_le (show c < f (4/5) by norm_num [c,f,k])
    (sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ (4/5-r)^2*((2*r-1)*(4/5)+r*(3*r-2)) +
      (4/5)^2*(4/5-r)^2)))

lemma Root.pos (h : Root r) : 0 < f r := lt_trans (by norm_num [c]) h.gap

lemma norm_eig (h : M.IsHermitian) :
    ‖M‖ = ‖(RCLike.ofReal ∘ h.eigenvalues : n → K)‖ := by
  conv_lhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]

lemma mem_iff : t ∈ spectrum ℝ M ↔ ∃ x : n → K, x ≠ 0 ∧ M *ᵥ x = t • x := by
  rw [spectrum.mem_iff,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,
    ← exists_mulVec_eq_zero_iff, Algebra.algebraMap_eq_smul_one]
  simp only [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,@eq_comm _ (t • _) (M *ᵥ _)]

lemma eig_le (h : M.IsHermitian) (ht : t ∈ spectrum ℝ M) : |t| ≤ ‖M‖ := by
  rw [h.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i,rfl⟩ := ht
  rw [norm_eig h]
  simpa using norm_le_pi_norm (RCLike.ofReal ∘ h.eigenvalues : n → K) i

lemma le_norm (h : M.IsHermitian) : M ≤ ‖M‖ • (1 : Mat n K) := by
  rw [← Algebra.algebraMap_eq_smul_one,le_algebraMap_iff_spectrum_le (show IsSelfAdjoint M from h)]
  exact fun t ht => (le_abs_self t).trans (eig_le h ht)

lemma Data.hermitian (d : Data P E Q F) : (word P E Q F).IsHermitian := by
  unfold Matrix.IsHermitian word
  simp only [conjTranspose_sub,conjTranspose_mul,herm d.pp,herm d.qq,d.e,d.j,mul_assoc]

lemma Data.interval (d : Data P E Q F) (hr : Root r) (ht : t ∈ spectrum ℝ (word P E Q F)) :
    -f r ≤ t ∧ t ≤ c := by
  have h : IsSelfAdjoint (word P E Q F) := d.hermitian
  refine ⟨(algebraMap_le_iff_le_spectrum h).mp ?_ t ht,
    (le_algebraMap_iff_spectrum_le h).mp ?_ t ht⟩
  · rw [Algebra.algebraMap_eq_smul_one,neg_smul,neg_le_iff_add_nonneg,add_comm]
    exact (d.lower hr).pos
  · rw [Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.mp d.upper.pos

theorem Data.norm (d : Data P E Q F) (hr : Root r) : ‖word P E Q F‖ ≤ f r := by
  rw [norm_eig d.hermitian,pi_norm_le_iff_of_nonneg hr.pos.le]
  intro i
  rw [Function.comp_apply,RCLike.norm_ofReal,abs_le]
  have h := d.interval hr (d.hermitian.eigenvalues_mem_spectrum_real i)
  exact ⟨h.1,h.2.trans hr.gap.le⟩

theorem Data.norm_eq (d : Data P E Q F) (hr : Root r) :
    ‖word P E Q F‖ = f r ↔ ∃ x : n → K, x ≠ 0 ∧ word P E Q F *ᵥ x = -(f r • x) := by
  simp_rw [← neg_smul]
  rw [← mem_iff]
  constructor
  · intro eq
    by_contra h
    have lt : ‖word P E Q F‖ < f r := by
      rw [norm_eig d.hermitian,pi_norm_lt_iff hr.pos]
      intro i
      rw [Function.comp_apply,RCLike.norm_ofReal,abs_lt]
      have hi := d.hermitian.eigenvalues_mem_spectrum_real i
      have g := d.interval hr hi
      exact ⟨g.1.lt_of_ne (fun e => h (e.symm ▸ hi)),g.2.trans_lt hr.gap⟩
    exact lt.ne eq
  · intro h
    exact (d.norm hr).antisymm (by simpa [abs_of_pos hr.pos] using eig_le d.hermitian h)

lemma norm_real (a : ℝ) (X : Mat n K) : ‖a • X‖ = ‖a‖ * ‖X‖ := by
  rw [← smul_one_smul K a X,norm_smul, RCLike.real_smul_eq_coe_mul,mul_one,RCLike.norm_ofReal,Real.norm_eq_abs]

lemma block_scale (a : ℝ) (A B C D : Mat n K) :
    block (a • A) (a • B) (a • C) (a • D) = a^4 • block A B C D := by
  simp only [block,smul_mul_assoc,mul_smul_comm,mul_add,add_mul]
  module

theorem sharp_all (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 ∧
    -(f r / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) ≤ block A B C D ∧
    block A B C D ≤ (c / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) := by
  let S := A+B+C+D
  have hs : 0 ≤ S := add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd
  by_cases h : S = 0
  · have e : A = 0 := le_antisymm (calc
      A ≤ S := by unfold S; exact ((le_add_of_nonneg_right hb).trans
        (le_add_of_nonneg_right hc)).trans (le_add_of_nonneg_right hd)
      _ = 0 := h) ha
    change A+B+C+D = 0 at h
    rw [h]
    simp [block,e]
  have ht := norm_pos_iff.mpr h
  have hi := inv_pos.mpr ht
  have s : ‖S‖⁻¹ • A + ‖S‖⁻¹ • B + ‖S‖⁻¹ • C + ‖S‖⁻¹ • D ≤ 1 := by
    rw [← smul_add,← smul_add,← smul_add]
    have g := ((sub_nonneg.mpr (le_norm hs.posSemidef.isHermitian)).posSemidef.smul hi.le).nonneg
    rw [smul_sub,inv_smul_smul₀ ht.ne',sub_nonneg] at g
    exact g
  have d := inputs (ha.posSemidef.smul hi.le).nonneg (hb.posSemidef.smul hi.le).nonneg
    (hc.posSemidef.smul hi.le).nonneg (hd.posSemidef.smul hi.le).nonneg s
  have b := d.norm hr
  rw [expansion,block_scale,norm_real,norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖S‖⁻¹ ^ 4),inv_pow,← div_eq_inv_mul,
    ← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  have lo := (d.lower hr).pos
  have up := d.upper.pos
  rw [expansion,block_scale,inv_pow] at lo up
  have ht' : 0 < ‖S‖^4 := by positivity
  have v := (lo.posSemidef.smul ht'.le).nonneg
  have w := (up.posSemidef.smul ht'.le).nonneg
  rw [smul_add,smul_comm (‖S‖^4) (4:ℝ),smul_inv_smul₀ ht'.ne'] at v
  rw [smul_sub,smul_comm (‖S‖^4) (4:ℝ),smul_inv_smul₀ ht'.ne'] at w
  refine ⟨?_,sub_nonneg.mp ?_,sub_nonneg.mp ?_⟩
  · change _ ≤ f r / 4 * ‖S‖^4
    linarith
  · convert (v.posSemidef.smul (show (0:ℝ) ≤ 1/4 by norm_num)).nonneg using 1
    unfold S
    module
  · convert (w.posSemidef.smul (show (0:ℝ) ≤ 1/4 by norm_num)).nonneg using 1
    unfold S
    module

theorem sharp_norm (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 := by
  exact (sharp_all hr ha hb hc hd).1
