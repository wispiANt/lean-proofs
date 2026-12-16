module

public import Duchi.Operators
public import Duchi.Parameters

@[expose] public section

/-! Each permutation assigns the list of weighted lines to the input labels
in one orthogonal summand. The norm of a nonempty product is the largest
weight among these assignments. Swapping labels transports the ranges. -/

noncomputable section
namespace Duchi
open Equiv Finset ContinuousLinearMap
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
lemma dot (x y z w : ℝ) : ⟪vec x y, vec z w⟫ = x*z + y*w := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

variable (u : ι → Plane) (w : ι → ℝ)

def line (v : Plane) (r : ℝ) : Op Plane := LinearMap.toContinuousLinearMap {
  toFun := fun x => (r*⟪v,x⟫) • v
  map_add' := by intros; simp [inner_add_right, mul_add, add_smul]
  map_smul' := by intros; simp [real_inner_smul_right, smul_smul, mul_left_comm] }

def blocks (i : ι) : Op (Space ι) := LinearMap.toContinuousLinearMap {
  toFun := fun x => WithLp.toLp 2 (fun σ : Perm ι => line (u (σ i)) (w (σ i)) (x σ))
  map_add' := by intros; apply PiLp.ext; intro σ; simp
  map_smul' := by intros; apply PiLp.ext; intro σ; simp }

lemma act (i : ι) (x : Space ι) (σ : Perm ι) :
    blocks u w i x σ = (w (σ i)*⟪u (σ i),x σ⟫) • u (σ i) := rfl

lemma symBlocks (i : ι) : star (blocks u w i) = blocks u w i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro σ _
  rw [act,act,real_inner_smul_left,real_inner_smul_right,real_inner_comm (x σ)]
  ring

lemma psdBlocks (hw : ∀ i, 0 ≤ w i) (i : ι) : PSD (blocks u w i) := by
  refine ⟨symBlocks .., fun x => ?_⟩
  rw [PiLp.inner_apply]
  apply sum_nonneg
  intro σ _
  rw [act,real_inner_smul_left,mul_assoc,← sq]
  exact mul_nonneg (hw _) (sq_nonneg _)

lemma projBlocks (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (i : ι) : Proj (blocks u w i) := by
  refine ⟨symBlocks .., ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro σ
  change blocks u w i (blocks u w i x) σ = _
  rw [act, act, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  rcases hw (σ i) with h|h <;> simp [h]

def equalRank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : ι → Op E) :=
  ∀ i j, Module.finrank ℝ (LinearMap.range (T i).toLinearMap) =
    Module.finrank ℝ (LinearMap.range (T j).toLinearMap)

lemma rankBlocks : equalRank (blocks u w) := by
  intro i j
  let R : Space ι →ₗ[ℝ] Space ι := {
    toFun := fun x => WithLp.toLp 2 fun σ => x (σ * swap i j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hr : Function.Involutive R := by
    intro x
    apply PiLp.ext
    intro σ
    change x (σ * swap i j * swap i j) = x σ
    simp [mul_assoc]
  let e := LinearEquiv.ofInvolutive R hr
  have comm (x : Space ι) : e (blocks u w i x) = blocks u w j (e x) := by
    apply PiLp.ext
    intro σ
    change blocks u w i x (σ * swap i j) = _
    rw [act, act, Perm.mul_apply, swap_apply_left]
    rfl
  apply LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)
  ext y
  constructor
  · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
    exact ⟨e x, (comm x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective x
    exact ⟨_,⟨z,rfl⟩,comm z⟩

def weight : List ι → ℝ
  | [] => 1
  | [i] => w i
  | i::j::l => w i * |⟪u i,u j⟫| * weight (j::l)

def run (l : List ι) (x : Space ι) := (l.map (blocks u w)).prod x

lemma step (i : ι) (l : List ι) (x : Space ι) (σ : Perm ι) :
    run u w (i::l) x σ = (w (σ i)*⟪u (σ i),run u w l x σ⟫) • u (σ i) := rfl

lemma runNorm (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (x : Space ι) (σ : Perm ι) (i : ι) (l : List ι) :
    ‖run u w (i::l) x σ‖ =
    weight u w ((i::l).map σ) * |⟪u (σ (l.getLast?.getD i)), x σ⟫| := by
  induction l generalizing i with
  | nil =>
    change ‖(w (σ i)*⟪u (σ i), x σ⟫) • u (σ i)‖ = w (σ i) * |⟪u (σ i),x σ⟫|
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)]
  | cons j l ih =>
    have e : (j::l).getLast?.getD i = l.getLast?.getD j := by cases l <;> simp [List.getLast?_eq_getLast_of_ne_nil]
    rw [e, List.map_cons,List.map_cons,weight, mul_assoc, ← List.map_cons, ← ih j,
      step, step, real_inner_smul_right, norm_smul, norm_smul, hu, hu, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul,abs_of_nonneg (hw _),abs_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma weight_nonneg (hw : ∀ i, 0 ≤ w i) (l : List ι) : 0 ≤ weight u w l := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    cases l with
    | nil => exact hw i
    | cons j l => rw [weight]; exact mul_nonneg (mul_nonneg (hw _) (abs_nonneg _)) ih

lemma blockUpper (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (i : ι) (l : List ι) (M : ℝ)
    (b : ∀ σ : Perm ι, weight u w ((i::l).map σ) ≤ M) :
    score (blocks u w) (i::l) ≤ M := by
  have mp := (weight_nonneg u w hw _).trans (b 1)
  apply opNorm_le_bound _ mp
  intro x
  change ‖run u w (i::l) x‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro σ _
  rw [runNorm u w hu hw,← mul_pow]
  have z := abs_real_inner_le_norm (u (σ (l.getLast?.getD i))) (x σ)
  rw [hu,one_mul] at z
  exact pow_le_pow_left₀ (mul_nonneg (weight_nonneg u w hw _) (abs_nonneg _))
    (mul_le_mul (b σ) z (abs_nonneg _) mp) _

lemma blockLower (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (i : ι) (l : List ι) (σ : Perm ι) :
    weight u w ((i::l).map σ) ≤ score (blocks u w) (i::l) := by
  let v := u (σ (l.getLast?.getD i))
  let x : Space ι := PiLp.single 2 σ v
  have hx : ‖x‖ = 1 := by simp [x,v,PiLp.norm_single,hu]
  have h := (PiLp.norm_apply_le (run u w (i::l) x) σ).trans
    (unit_bound ((List.map (blocks u w) (i::l)).prod) hx)
  rw [runNorm u w hu hw, show x σ = v by simp [x], show v = u (σ (l.getLast?.getD i)) from rfl,
    real_inner_self_eq_norm_sq, hu,one_pow,abs_one,mul_one] at h
  exact h

lemma blockMax (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (i : ι) (l : List ι) :
    ∃ σ : Perm ι, score (blocks u w) (i::l) = weight u w ((i::l).map σ) := by
  obtain ⟨σ,_,h⟩ := exists_max_image univ
    (fun σ : Perm ι => weight u w ((i::l).map σ)) univ_nonempty
  exact ⟨σ,le_antisymm (blockUpper u w hu hw i l _ fun τ => h τ (mem_univ _))
    (blockLower u w hu hw i l σ)⟩

lemma blockInvariant (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (i : ι) (l : List ι) (τ : Perm ι) :
    score (blocks u w) ((i::l).map τ) = score (blocks u w) (i::l) := by
  rw [List.map_cons]
  apply le_antisymm
  · apply blockUpper u w hu hw
    intro σ
    rw [← List.map_cons, List.map_map]
    exact blockLower u w hu hw i l (σ*τ)
  · apply blockUpper u w hu hw
    intro σ
    have h := blockLower u w hu hw (τ i) (l.map τ) (σ*τ⁻¹)
    rw [← List.map_cons,List.map_map,
      show ⇑(σ * τ⁻¹) ∘ ⇑τ = ⇑σ by ext; simp] at h
    exact h

end Duchi
