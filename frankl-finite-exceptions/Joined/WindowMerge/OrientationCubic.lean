module

public import Joined.WindowMerge.MergeCoefficientVariance
public import Joined.WindowMerge.SlotReplacement
public import Joined.WindowMerge.SmoothMergeFullScore

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section
def orientationCubic (v : Fin 3 → ℝ) : ℝ :=
  𝔼 e : StartLetters, cubicMergeTerm (v (e ⟨0,Nat.zero_lt_succ 2⟩)) (v (e ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)) (v (e ⟨2,Nat.lt_succ_self 2⟩))

def tripleDrift (v : Fin 3 → ℝ) : ℝ :=
  𝔼 e : StartLetters, (v (e ⟨0,Nat.zero_lt_succ 2⟩)-v (e ⟨2,Nat.lt_succ_self 2⟩))^2/((2:ℕ):ℝ)

def slotScore {n : ℕ} (v : Fin n → Fin 3 → ℝ) (base : ℝ) (x : Fin n → Fin 3) :=
  base+∑ i, v i (x i)

theorem joint_average_error {I : Type*} [Fintype I]
    (J H : I → I → ℝ) (X Y C : ℝ)
    (hJ : ∀ a b, 0 ≤ J a b) (hm : ∑ a, ∑ b, J a b = 1)
    (h : ∀ a b, |X-Y*H a b| ≤ C) :
    |X-Y*(∑ a, ∑ b, J a b*H a b)| ≤ C := by
  have he : X-Y*(∑ a, ∑ b, J a b*H a b) =
      ∑ a, ∑ b, J a b*(X-Y*H a b) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_left_comm (J _ _) Y,
      ← mul_sum,hm,one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, ∑ b, J a b*C := by
      refine sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      rw [abs_mul,abs_of_nonneg (hJ a b)]
      exact mul_le_mul_of_nonneg_left (h a b) (hJ a b)
    _ = C := by simp only [← sum_mul,hm,one_mul]

theorem smooth_orientation_pairing (v : Fin 3 → ℝ) (κ τ : ℝ)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M D a b : ℝ)
    (hM : ∀ t, |deriv g t| ≤ M) (hD : ∀ x y, |deriv g x-deriv g y| ≤ D*|x-y|)
    (hM₀ : 0 ≤ M) (hD₀ : 0 ≤ D) (u w : Fin 3) :
    |(∑ i, ∑ j, tripleJumpKernel v κ i j*g (a+v i)*g (b+v j)) -
      κ*orientationCubic v*(deriv g (a+v u)*deriv g (b+v w))| ≤
      32*κ*D*M*τ^2*(∑ j, (v j)^2) := by
  rw [triple_jump_kernel_pairing v (fun i => g (a+v i)) (fun j => g (b+v j)) κ]
  rw [← Fintype.expect_eq_sum_div_card,orientationCubic,Finset.mul_expect,Finset.expect_mul,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  apply le_trans (b := 𝔼 _ : StartLetters, 32*κ*D*M*τ^2*(∑ j, (v j)^2))
  · apply Finset.expect_le_expect
    intro e _
    have h := smooth_triple_kernel_restore g hg M D τ κ a b (v (e 0)) (v (e 1)) (v (e 2))
      (v u) (v w) hM hD hM₀ hD₀ hτ hκ (hv _) (hv _) (hv _) (hv _) (hv _)
    have he (i) : (v i)^2 ≤ ∑ j, (v j)^2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
    have hle : (v (e 0))^2+(v (e 1))^2 ≤ 2*∑ j, (v j)^2 := by
      linarith only [he (e 0),he (e 1)]
    simp only [cubicMergeTerm,← mul_assoc]
    exact h.trans ((mul_le_mul_of_nonneg_left hle (by positivity :
      0 ≤ 16*κ*D*M*τ^2)).trans_eq (by ring))
  simp

theorem actual_joint_product_mass {n : ℕ} (J : Fin n → Fin 3 → Fin 3 → ℝ)
    (hJ : ∀ i, ∑ a, ∑ b, J i a b = 1) :
    (∑ a : Fin n → Fin 3, ∑ b : Fin n → Fin 3, ∏ i, J i (a i) (b i)) = 1 := by
  have he (a : Fin n → Fin 3) := Fintype.prod_sum (fun i b => J i (a i) b)
  simp_rw [← he]
  rw [← Fintype.prod_sum (fun i a => ∑ b, J i a b)]
  simp only [hJ,prod_const_one]

theorem slot_score_insert {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → Fin 3 → ℝ)
    (base : ℝ) (x : Fin n → Fin 3) (u : Fin 3) :
    slotScore v base (i.insertNth u x) =
      slotScore (fun j => v (i.succAbove j)) base x+v i u := by
  unfold slotScore
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring
end
end WindowMerge
