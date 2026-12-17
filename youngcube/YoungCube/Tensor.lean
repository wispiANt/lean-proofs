/-
Adapted from BinaryFourier/YoungTensor.lean in VjekoKovac/lean-binary-fourier
d7263e8cda4702b10f2eaea0099899b1b5a1a9d0 (Apache-2.0)
by Tonći Crmarić, Vjekoslav Kovač and Shobu Shiraki.
Changes: mixed input exponents including infinity, squared scalar bound,
and a multiplicative constant for each coordinate.
-/
module
public import YoungCube.Defs
public import BinaryFourier.YoungTensor
import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory BinaryFourier BinaryFourier.YoungTensor
open scoped ENNReal NNReal
namespace YoungCube

private def conv {d : ℕ} (f g : Cube d → ℝ≥0) (z : SumCube d) : ℝ≥0 :=
  ∑ x : Cube d, ∑ y : Cube d,
    if ∀ i, (x i).val + (y i).val = (z i).val then f x * g y else 0

private theorem sum_cons {d : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin (d + 1) → α) → M) :
    ∑ v, f v = ∑ x : Fin d → α, ∑ a : α, f (Fin.cons a x) := by
  let e := Fin.consEquiv (n := d) (fun _ => α)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem finiteNorm_slice {d : ℕ} {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p)
    (f : (Fin (d + 1) → α) → ℝ≥0) :
    finiteNorm p f = finiteNorm p (fun x : Fin d → α => finiteNorm p (fun a => f (Fin.cons a x))) := by
  simp only [finiteNorm, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  rw [sum_cons]

private theorem finiteNorm_zero {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) :
    finiteNorm p (fun _ : α => 0) = 0 := by simp [finiteNorm, NNReal.zero_rpow hp.ne', hp.ne']

private theorem finiteNorm_mono {α : Type*} [Fintype α] {p : ℝ} (hp : 0 ≤ p)
    {f g : α → ℝ≥0} (hg : ∀ x, f x ≤ g x) : finiteNorm p f ≤ finiteNorm p g := by
  unfold finiteNorm
  gcongr with x
  exact hg x

private theorem finiteNorm_sum_le {α β : Type*} [Fintype α] [Fintype β] (p : ℝ) (hp : 1 ≤ p)
    (F : β → α → ℝ≥0) : finiteNorm p (fun x => ∑ b, F b x) ≤ ∑ b, finiteNorm p (F b) := by
  classical
  have chain (s : Finset β) : finiteNorm p (fun x => ∑ b ∈ s, F b x) ≤ ∑ b ∈ s, finiteNorm p (F b) := by
    induction s using Finset.induction_on with
    | empty => simp [finiteNorm_zero (zero_lt_one.trans_le hp)]
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (NNReal.Lp_add_le Finset.univ (F b) (fun x => ∑ c ∈ s, F c x) hp).trans
        (add_le_add le_rfl ih)
  exact chain Finset.univ

private theorem conv_slice {d : ℕ} (f g : Cube (d+1) → ℝ≥0) (z : SumCube d) (k : Fin 3) :
    conv f g (Fin.cons k z) = ∑ x : Cube d, ∑ y : Cube d,
      if ∀ i, (x i).val + (y i).val = (z i).val then
        digitConv (fun a => f (Fin.cons a x)) (fun a => g (Fin.cons a y)) k else 0 := by
  classical
  unfold conv
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [sum_cons (d := d) (α := Fin 2)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ i, (x i).val + (y i).val = (z i).val
  · simp [digitConv, Fin.forall_fin_succ, h]
  · simp [Fin.forall_fin_succ, h]


private def inputNorm {α : Type} [Fintype α] (p : ℝ≥0∞) (f : α → ℝ≥0) : ℝ≥0 :=
  if p = ⊤ then Finset.univ.sup f else finiteNorm p.toReal f

private theorem input_slice {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (f : Cube (d + 1) → ℝ≥0) :
    inputNorm p f = inputNorm p (fun x : Cube d => inputNorm p (fun a => f (Fin.cons a x))) := by
  by_cases ht : p = ⊤
  · simp only [inputNorm, ht, ite_true]
    apply le_antisymm
    · apply Finset.sup_le
      intro v _
      obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.consEquiv (n := d) (fun _ => Fin 2)).surjective v
      exact le_trans (Finset.le_sup (f := fun i => f (Fin.cons i x)) (Finset.mem_univ a))
        (Finset.le_sup (f := fun y : Cube d => Finset.univ.sup fun i => f (Fin.cons i y)) (Finset.mem_univ x))
    · exact Finset.sup_le fun x _ => Finset.sup_le fun a _ => Finset.le_sup (Finset.mem_univ _)
  · simp only [inputNorm, ite_eq_right ht]
    exact finiteNorm_slice _ (ENNReal.toReal_pos hp ht) f

private theorem input_zero {p : ℝ≥0∞} (hp : p ≠ 0) (f : Cube 0 → ℝ≥0) :
    inputNorm p f = f default := by
  by_cases ht : p = ⊤
  · apply le_antisymm
    · simp only [inputNorm, ht, ite_true]
      exact Finset.sup_le fun v _ => le_of_eq (congrArg f (Subsingleton.elim _ _))
    · simp only [inputNorm, ht, ite_true]
      exact Finset.le_sup (Finset.mem_univ _)
  · have h := (ENNReal.toReal_pos hp ht).ne'
    simp [inputNorm, ht, finiteNorm, ← NNReal.rpow_mul, h]
    exact congrArg f (Subsingleton.elim _ _)

private theorem finiteNorm_scale {α : Type} [Fintype α] (C : ℝ≥0) (f : α → ℝ≥0) :
    finiteNorm 2 (fun x => C * f x) = C * finiteNorm 2 f := by
  simp only [finiteNorm, NNReal.mul_rpow, ← Finset.mul_sum, ← NNReal.rpow_mul]
  norm_num

private theorem conv_tensor {p q : ℝ≥0∞} {C : ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0)
    (hfour : ∀ f g : Fin 2 → ℝ≥0, finiteNorm 2 (digitConv f g) ≤ C * (inputNorm p f * inputNorm q g))
    (d : ℕ) (f g : Cube d → ℝ≥0) :
    finiteNorm 2 (conv f g) ≤ C ^ d * (inputNorm p f * inputNorm q g) := by
  induction d with
  | zero =>
    rw [input_zero hp, input_zero hq]
    simp [finiteNorm, conv]
    rw [← NNReal.rpow_natCast_mul]
    norm_num
    exact le_of_eq (congrArg (fun v => f v * g v) (Subsingleton.elim _ _))
  | succ d ih =>
    let F (x : Cube d) (a : Fin 2) := f (Fin.cons a x)
    let G (x : Cube d) (a : Fin 2) := g (Fin.cons a x)
    let f' x := inputNorm p (F x)
    let g' x := inputNorm q (G x)
    have hlocal (z : SumCube d) : finiteNorm 2 (fun k => conv f g (Fin.cons k z)) ≤ C * conv f' g' z := by
      rw [show (fun k => conv f g (Fin.cons k z)) = (fun k => ∑ x : Cube d, ∑ y : Cube d,
        if ∀ i, (x i).val + (y i).val = (z i).val then digitConv (F x) (G y) k else 0) from
        funext (conv_slice f g z)]
      unfold conv
      rw [Finset.mul_sum]
      apply (finiteNorm_sum_le 2 (by norm_num) _).trans
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.mul_sum]
      apply (finiteNorm_sum_le 2 (by norm_num) _).trans
      apply Finset.sum_le_sum
      intro y _
      by_cases h : ∀ i, (x i).val + (y i).val = (z i).val
      · simpa [h, f', g'] using hfour (F x) (G y)
      · simp [h, finiteNorm_zero (by norm_num : (0:ℝ) < 2)]
    rw [finiteNorm_slice 2 (by norm_num), input_slice hp f, input_slice hq g]
    refine (finiteNorm_mono (by norm_num : (0:ℝ) ≤ 2) hlocal).trans ?_
    rw [finiteNorm_scale, pow_succ', mul_assoc]
    exact mul_le_mul_right (ih f' g') C

private theorem cubeNorm_finite {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (f : α → ℂ) :
    cubeNorm p f = (finiteNorm p.toReal (fun x => ‖f x‖₊) : ℝ≥0∞) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (by fun_prop), lintegral_count,
    tsum_fintype, finiteNorm, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, eNorm_eq_nnNorm]

private theorem nnNorm_convolution_le {d : ℕ} (f g : Cube d → ℂ) (z : SumCube d) :
    ‖convolution f g z‖₊ ≤ conv (fun x => ‖f x‖₊) (fun y => ‖g y‖₊) z := by
  unfold convolution conv
  apply (nnNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  apply (nnNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro y _
  split <;> simp_all


private theorem cube_input {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (f : Cube d → ℂ) :
    cubeNorm p f = (inputNorm p (fun x => ‖f x‖₊) : ℝ≥0∞) := by
  unfold inputNorm
  split
  · subst p
    rw [cubeNorm, eLpNorm_exponent_top (by fun_prop), eLpNormEssSup, essSup_count,
      ENNReal.coe_finset_sup, Finset.sup_univ_eq_iSup]
    simp only [eNorm_eq_nnNorm]
  · exact cubeNorm_finite hp ‹_› f

private theorem input_sq (p : ℝ≥0∞) (f : Fin 2 → ℝ≥0) :
    (inputNorm p f : ℝ)^2 = pairSq p (f 0) (f 1) := by
  unfold inputNorm pairSq
  split
  · have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
    simp [hu]
  · simp only [finiteNorm, Fin.sum_univ_two, NNReal.coe_rpow, NNReal.coe_add]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring

private theorem output_sq (f g : Fin 2 → ℝ≥0) :
    (finiteNorm 2 (digitConv f g) : ℝ)^2 = outSq (f 0) (f 1) (g 0) (g 1) := by
  simp only [finiteNorm, NNReal.coe_rpow]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num [digitConv, Fin.sum_univ_three, Fin.sum_univ_two, outSq]
  ring

theorem tensor {p q : ℝ≥0∞} {K : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hs : Scalar p q K) (d : ℕ) (f g : Cube d → ℂ) :
    cubeNorm 2 (convolution f g) ≤ ENNReal.ofReal (Real.sqrt K) ^ d * (cubeNorm p f * cubeNorm q g) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq0 := (zero_lt_one.trans_le hq).ne'
  let C : ℝ≥0 := Real.toNNReal (Real.sqrt K)
  have hfour (u v : Fin 2 → ℝ≥0) :
      finiteNorm 2 (digitConv u v) ≤ C * (inputNorm p u * inputNorm q v) := by
    rw [← NNReal.coe_le_coe]
    apply le_of_sq_le_sq _ (by positivity)
    rw [output_sq, NNReal.coe_mul, NNReal.coe_mul, mul_pow, mul_pow, input_sq, input_sq,
      show (C : ℝ) = Real.sqrt K from Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
    exact hs _ _ _ _ (u 0).property (u 1).property (v 0).property (v 1).property
  rw [cubeNorm_finite (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num), cube_input hp0, cube_input hq0,
    ENNReal.toReal_ofNat, show ENNReal.ofReal (Real.sqrt K) = C from rfl,
    ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact (finiteNorm_mono (by norm_num : (0:ℝ) ≤ 2) (nnNorm_convolution_le f g)).trans
    (conv_tensor hp0 hq0 hfour d _ _)

end YoungCube
