module

public import Foundation
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

@[expose] public section

/-! The high Schur complement at y = 4x + z. The parameter t is 1/√x.
Continuity of the ordered spectrum is from Tau Ceti (Apache 2.0).
No spectral gap assumption within the high cluster. -/
noncomputable section
namespace Trees335.Odd
open Matrix Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def shifted (A : Matrix I I ℝ) (f g : I → ℝ) (d z t : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => A i j +
    (Real.sqrt (4 + z*t^2) * f i + t*g i) * (Real.sqrt (4 + z*t^2) * f j + t*g j) /
      (3 + (z-d)*t^2)

omit [DecidableEq I] [Fintype I] in
theorem shifted_hermitian {A : Matrix I I ℝ} (h : A.IsHermitian)
    (f g : I → ℝ) (d z t : ℝ) : (shifted A f g d z t).IsHermitian := by
  ext i j
  have eq : A j i = A i j := by simpa using congrArg (fun M => M i j) h.eq
  simp only [conjTranspose_apply, shifted, of_apply, star_trivial, eq]
  rw [mul_comm (_ + _)]

omit [DecidableEq I] [Fintype I] in
theorem shifted_zero (A : Matrix I I ℝ) (f g : I → ℝ) (d z : ℝ) :
    shifted A f g d z 0 = Matrix.of (fun i j => A i j + 4/3*f i*f j) := by
  ext i j
  simp [shifted, show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  ring

theorem ordered_above {A : Matrix I I ℝ} (h : A.IsHermitian)
    (i : Fin (Fintype.card I)) (z : ℝ) :
    negDim (z • (1 : Matrix I I ℝ) - A) (i.val+1) ↔ z < h.eigenvalues₀ i := by
  rw [above_count h]
  let e : I ≃ Fin (Fintype.card I) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have card : Fintype.card {j // z < h.eigenvalues j} =
      Fintype.card {j // z < h.eigenvalues₀ j} :=
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [card, Fintype.card_subtype]
  constructor
  · intro hc
    by_contra he
    have sub : Finset.univ.filter (fun j => z < h.eigenvalues₀ j) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hji
      exact he (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (h.eigenvalues₀_antitone hji))
    have c := Finset.card_le_card sub
    rw [Fin.card_Iio] at c
    omega
  · intro he
    rw [← Fin.card_Iic]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans_le
      (h.eigenvalues₀_antitone (Finset.mem_Iic.mp hj))⟩

theorem shift_continuous {A : Matrix I I ℝ} (h : A.IsHermitian)
    (f g : I → ℝ) (d z : ℝ) (i : Fin (Fintype.card I)) :
    Tendsto (fun t => (shifted_hermitian h f g d z t).eigenvalues₀ i) (𝓝 0)
      (𝓝 ((shifted_hermitian h f g d z 0).eigenvalues₀ i)) := by
  let M (t : ℝ) : {A : Matrix I I ℝ // A.IsHermitian} :=
    ⟨_, shifted_hermitian h f g d z t⟩
  have hm : Tendsto M (𝓝 0) (𝓝 (M 0)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (shifted A f g d z) (𝓝 0) (𝓝 (shifted A f g d z 0))
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    simp only [shifted, of_apply]
    apply Tendsto.const_add
    apply Tendsto.div
    · exact (show Continuous (fun t : ℝ =>
        (Real.sqrt (4 + z*t^2) * f j + t*g j) *
        (Real.sqrt (4 + z*t^2) * f k + t*g k)) by fun_prop).continuousAt
    · exact (show Continuous (fun t : ℝ => 3 + (z-d)*t^2) by fun_prop).continuousAt
    · norm_num
  exact tendsto_pi_nhds.mp (Matrix.continuous_eigenvalues₀.continuousAt.tendsto.comp hm) i
private theorem ev_eq {A B : Matrix I I ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian) (e : A = B) :
    ha.eigenvalues₀ = hb.eigenvalues₀ := by subst B; rfl


/-- Pointwise inertia comparisons suffice even when a limiting eigenvalue repeats. -/
theorem high_limit {A : Matrix I I ℝ} (h : A.IsHermitian)
    (f g : I → ℝ) (d : ℝ) (i : Fin (Fintype.card I))
    {α : Type} {l : Filter α} {t : α → ℝ} (ht : Tendsto t l (𝓝 0))
    {w : α → ℝ}
    (counts : ∀ z : ℝ, ∀ᶠ a in l, z < w a ↔
      negDim (z • (1 : Matrix I I ℝ) - shifted A f g d z (t a)) (i.val+1)) :
    Tendsto w l (𝓝 ((shifted_hermitian h f g d 0 0).eigenvalues₀ i)) := by
  have cv (z : ℝ) : Tendsto
      (fun a => (shifted_hermitian h f g d z (t a)).eigenvalues₀ i) l
      (𝓝 ((shifted_hermitian h f g d 0 0).eigenvalues₀ i)) := by
    have eq : shifted A f g d z 0 = shifted A f g d 0 0 := by rw [shifted_zero, shifted_zero]
    have ev : (shifted_hermitian h f g d z 0).eigenvalues₀ =
        (shifted_hermitian h f g d 0 0).eigenvalues₀ := by
      exact ev_eq (shifted_hermitian h f g d z 0) (shifted_hermitian h f g d 0 0) eq
    rw [← ev]
    exact (shift_continuous h f g d z i).comp ht
  rw [tendsto_order]
  constructor
  · intro z hz
    filter_upwards [counts z, (cv z).eventually_const_lt hz] with a ha hb
    exact ha.mpr ((ordered_above (shifted_hermitian h f g d z (t a)) i z).mpr hb)
  · intro z hz
    obtain ⟨y,hy,hz'⟩ := exists_between hz
    filter_upwards [counts y, (cv y).eventually_lt_const hy] with a ha hb
    exact lt_of_le_of_lt (le_of_not_gt fun hw =>
      hb.not_ge ((ordered_above (shifted_hermitian h f g d y (t a)) i y).mp
        (ha.mp hw)).le) hz'

omit [DecidableEq I] in
theorem negDim_scale (A : Matrix I I ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    negDim (a • A) k ↔ negDim A k := by
  unfold negDim
  apply exists_congr
  intro X
  have neg (x : ℝ) : a * x < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_right₀ ha : a*x < a*0 ↔ x < 0)
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, neg]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem scalar_pivot (A : Matrix I I ℝ) (B : Matrix I J ℝ) (k : ℕ)
    {a : ℝ} (ha : 0 < a) :
    negDim (fromBlocks A B Bᵀ (a • (1 : Matrix J J ℝ))) k ↔
    negDim (A - a⁻¹ • (B * Bᵀ)) k := by
  let D := a • (1 : Matrix J J ℝ)
  have hd : D.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j; simp [D, Matrix.one_apply, eq_comm]
    intro v
    rw [star_trivial, show D = a • (1 : Matrix J J ℝ) from rfl, smul_mulVec, one_mulVec, dotProduct_smul]
    exact mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have r : D * (a⁻¹ • (1 : Matrix J J ℝ)) = 1 := by
    simp [D, smul_smul, ha.ne']
  have l : (a⁻¹ • (1 : Matrix J J ℝ)) * D = 1 := by
    simp [D, smul_smul, ha.ne']
  let : Invertible D := ⟨_,l,r⟩
  have e := schur_negDim A B D hd k
  rw [Matrix.inv_eq_right_inv r, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at e
  exact e

theorem hub_pivot (F : Matrix I I ℝ) (B : Matrix I J ℝ) (k : ℕ)
    {a : ℝ} (ha : 0 < a) :
    negDim (a • (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) - fromBlocks F B Bᵀ 0) k ↔
    negDim (a^2 • (1 : Matrix I I ℝ) - a • F - B * Bᵀ) k := by
  have block : a • (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) - fromBlocks F B Bᵀ 0 =
      fromBlocks (a • 1 - F) (-B) (-B)ᵀ (a • (1 : Matrix J J ℝ)) := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  rw [block, scalar_pivot _ _ _ ha, ← negDim_scale (_ - _ • _) k ha]
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
    transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sq]

def arm (f g : I → ℝ) (z t : ℝ) : Matrix I Unit ℝ :=
  Matrix.of fun i _ => -(Real.sqrt (4 + z*t^2) * f i + t*g i)

theorem low_pivot (A : Matrix I I ℝ) (f g : I → ℝ) (d z t : ℝ)
    (k : ℕ) (pos : 0 < 3 + (z-d)*t^2) :
    negDim (fromBlocks (z • 1 - A) (arm f g z t) (arm f g z t)ᵀ
      ((3+(z-d)*t^2) • (1 : Matrix Unit Unit ℝ))) k ↔
    negDim (z • (1 : Matrix I I ℝ) - shifted A f g d z t) k := by
  rw [scalar_pivot _ _ _ pos]
  apply Eq.to_iff
  apply congrArg (fun M => negDim M k)
  ext i j
  simp [shifted, arm, Matrix.mul_apply, div_eq_mul_inv]
  ring

/-- Convert a bounded squared shift into the scaled contribution to the loss. -/
theorem loss_one {α : Type} {l : Filter α} {s u : α → ℝ} {a b : ℝ}
    (hs : Tendsto s l atTop) (ha : 0 < a) (hu : ∀ᶠ x in l, 0 ≤ u x)
    (shift : Tendsto (fun x => (u x)^2 - (a*s x)^2) l (𝓝 b)) :
    Tendsto (fun x => 16 * (s x)^2 * (u x - a*s x)^2) l (𝓝 ((2*b/a)^2)) := by
  have sp : ∀ᶠ x in l, 0 < s x := hs.eventually (eventually_gt_atTop 0)
  have ratio : Tendsto (fun x => u x / s x) l (𝓝 a) := by
    have t := ((shift.mul ((tendsto_inv_atTop_zero.comp hs).pow 2)).add
      (tendsto_const_nhds (x := a^2))).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Real.sqrt_sq ha.le,
      Function.comp_apply] at t
    apply t.congr'
    filter_upwards [sp,hu] with x hx h
    rw [Real.sqrt_eq_iff_eq_sq] <;> first | positivity | (field_simp; nlinarith)
  have lim := ((shift.const_mul 4).div (ratio.add_const a) (by linarith : a+a ≠ 0)).pow 2
  rw [show 4*b/(a+a) = 2*b/a by field_simp; ring] at lim
  apply lim.congr'
  filter_upwards [sp,hu] with x hx h
  have den : u x / s x + a ≠ 0 := by positivity
  dsimp
  rw [show 4*(u x ^ 2 - (a*s x)^2) / (u x/s x+a) = 4*s x*(u x-a*s x) by
    apply (div_eq_iff den).mpr
    field_simp
    ring]
  ring

/-- Formula (3), including the low component obtained from the fixed sum of squares. -/
theorem loss_limit {α : Type} {l : Filter α} {s v : α → ℝ} {u : I → α → ℝ}
    {P : Matrix I I ℝ} (h : P.IsHermitian) (hs : Tendsto s l atTop)
    (hv : ∀ᶠ x in l, 0 ≤ v x) (hu : ∀ i, ∀ᶠ x in l, 0 ≤ u i x)
    (mass : ∀ᶠ x in l, (∑ i, (u i x)^2) + (v x)^2 =
      (Fintype.card I * 4 + 1 : ℝ) * (s x)^2)
    (hi : ∀ i, Tendsto (fun x => (u i x)^2 - (2*s x)^2) l (𝓝 (h.eigenvalues i))) :
    Tendsto (fun x => 16*(s x)^2 * ((∑ i, (u i x - 2*s x)^2) + (v x - s x)^2)) l
      (𝓝 ((P^2).trace + 4*P.trace^2)) := by
  have low : Tendsto (fun x => (v x)^2 - (1*s x)^2) l (𝓝 (-P.trace)) := by
    have tr : P.trace = ∑ i, h.eigenvalues i := by simpa using h.trace_eq_sum_eigenvalues
    rw [tr]
    apply (tendsto_finsetSum Finset.univ (fun i _ => hi i)).neg.congr'
    filter_upwards [mass] with x e
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have high (i : I) :
      Tendsto (fun x => 16*(s x)^2 * (u i x - 2*s x)^2) l (𝓝 (h.eigenvalues i ^ 2)) := by
    simpa using loss_one hs (by norm_num : (0:ℝ) < 2) (hu i) (hi i)
  have one := loss_one hs (by norm_num : (0:ℝ) < 1) hv low
  rw [show (2 * -P.trace / 1)^2 = 4*P.trace^2 by ring] at one
  rw [moment h]
  simpa only [one_mul, mul_add, Finset.mul_sum] using
    (tendsto_finsetSum Finset.univ (fun i _ => high i)).add one
end Trees335.Odd
