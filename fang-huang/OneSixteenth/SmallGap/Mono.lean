module
public import OneSixteenth.SmallGap.Walsh

@[expose] public section


/-! `F(z) = Σ_j W_j z^j` is nondecreasing on `[-1, 1]` for down-closed `F`: its derivative
is the sum over coordinates `i` of the `z`-noise stabilities of the half-differences
`q_i = (f|_{x_i=0} - f|_{x_i=1})/2 ≥ 0`. -/
namespace FangHuang
namespace SG
open Finset LC
variable {n : ℕ}

/-- Noise stability of a nonnegative function is nonnegative for `|z| ≤ 1`. -/
theorem stab_nonneg (g : Vertex n → ℝ) (hg : ∀ x, 0 ≤ g x) (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ ∑ T : Finset (Fin n), z ^ T.card * ft g T ^ 2 := by
  have hprod (x y : Vertex n) : ∑ T : Finset (Fin n), z ^ T.card * (chi T x * chi T y) =
      ∏ i, (1 + z * (sg (x i) * sg (y i))) := by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun T _ => ?_
    rw [chi, chi, ← prod_mul_distrib, ← prod_const, ← prod_mul_distrib]
    rfl
  have hfac (x y : Vertex n) : 0 ≤ ∏ i, (1 + z * (sg (x i) * sg (y i))) := by
    refine prod_nonneg fun i _ => ?_
    have := abs_le.mp hz
    cases x i <;> cases y i <;> simp [sg] <;> linarith
  have e (T : Finset (Fin n)) : z ^ T.card * ft g T ^ 2 =
      (∑ x, ∑ y, g x * g y * (z ^ T.card * (chi T x * chi T y))) / (2^n * 2^n) := by
    simp only [ft, ex]
    rw [div_pow, sq, sq, sum_mul_sum, mul_div_assoc']
    congr 1
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    ring
  simp_rw [e]
  rw [← sum_div]
  refine div_nonneg ?_ (by positivity)
  rw [sum_comm]
  refine sum_nonneg fun x _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun y _ => ?_
  rw [← mul_sum, hprod]
  exact mul_nonneg (mul_nonneg (hg x) (hg y)) (hfac x y)

section
variable (F : Finset (Vertex n)) (hd : DownClosed F)

/-- The coordinate derivative of `F` along `i`. -/
theorem coord_stab (i : Fin n) (z : ℝ) :
    ∑ S : Finset (Fin n), (if i ∈ S then z ^ (S.card - 1) else 0) * ft (ind 16 F) S ^ 2 =
      ∑ T : Finset (Fin n), z ^ T.card *
        ft (fun x => ind 8 (sec F i false) x - ind 8 (sec F i true) x) T ^ 2 := by
  set r : Vertex n → ℝ := fun x => ind 8 (sec F i false) x + ind 8 (sec F i true) x
  set q : Vertex n → ℝ := fun x => ind 8 (sec F i false) x - ind 8 (sec F i true) x
  have hr : TInv i r := fun x => by
    simp only [r]; rw [ind_sec_inv F i 8 false x, ind_sec_inv F i 8 true x]
  have hq : TInv i q := fun x => by
    simp only [q]; rw [ind_sec_inv F i 8 false x, ind_sec_inv F i 8 true x]
  have hc (S : Finset (Fin n)) : ft (ind 16 F) S = ft r S + ft q (flipI i S) := by
    rw [show ind 16 F = fun x => r x + q x * chi {i} x from funext (decomp F i), ft_add, ft_mul_chi]
  have re := Equiv.sum_comp (Function.Involutive.toPerm (flipI i) (flipI_flipI i))
    (fun T => z ^ T.card * ft q T ^ 2)
  rw [← re]
  refine sum_congr rfl fun S _ => ?_
  change _ = z ^ (flipI i S).card * ft q (flipI i S) ^ 2
  by_cases h : i ∈ S
  · rw [if_pos h, hc, ft_inv_zero i r hr h, zero_add]
    have : flipI i S = S.erase i := by unfold flipI; rw [if_pos h]
    rw [this, card_erase_of_mem h]
  · rw [if_neg h, zero_mul]
    have : i ∈ flipI i S := by unfold flipI; rw [if_neg h]; exact mem_insert_self i S
    rw [ft_inv_zero i q hq this]; ring

include hd in
theorem deriv_nonneg (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ ∑ S : Finset (Fin n), ((S.card : ℝ) * z ^ (S.card - 1)) * ft (ind 16 F) S ^ 2 := by
  have e : ∑ S : Finset (Fin n), ((S.card : ℝ) * z ^ (S.card - 1)) * ft (ind 16 F) S ^ 2 =
      ∑ i, ∑ S : Finset (Fin n), (if i ∈ S then z ^ (S.card - 1) else 0) * ft (ind 16 F) S ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_mul, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [e]
  refine sum_nonneg fun i _ => ?_
  rw [coord_stab]
  refine stab_nonneg _ (fun x => ?_) z hz
  have := ind_mono (sec_true_sub F i hd) x
  linarith

include hd in
/-- **Monotonicity of `F`** on `[-1, 1]`. -/
theorem Fz_mono : MonotoneOn (fun z : ℝ => ∑ S : Finset (Fin n), z ^ S.card * ft (ind 16 F) S ^ 2)
    (Set.Icc (-1) 1) := by
  have hd' (z : ℝ) : HasDerivAt (fun z : ℝ => ∑ S : Finset (Fin n), z ^ S.card * ft (ind 16 F) S ^ 2)
      (∑ S : Finset (Fin n), ((S.card : ℝ) * z ^ (S.card - 1)) * ft (ind 16 F) S ^ 2) z := by
    have := HasDerivAt.sum (u := (univ : Finset (Finset (Fin n))))
      (A := fun S z => z ^ S.card * ft (ind 16 F) S ^ 2)
      (A' := fun S => ((S.card : ℝ) * z ^ (S.card - 1)) * ft (ind 16 F) S ^ 2) (x := z)
      (fun S _ => (hasDerivAt_pow S.card z).mul_const _)
    convert this using 1
    funext y; simp
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
    (fun z _ => (hd' z).continuousAt.continuousWithinAt)
    (fun z _ => (hd' z).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  rw [(hd' z).deriv]
  exact deriv_nonneg F hd z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)

end

end SG
end FangHuang
