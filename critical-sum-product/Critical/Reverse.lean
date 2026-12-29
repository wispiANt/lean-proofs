module
public import Critical.One
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Set
namespace Critical.Cert
variable {a v : ℝ}

theorem reverse_log (ha : a ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-a)*(v^a-1) ≤ a * log (a+(1-a)*v) := by
  let f := fun x : ℝ => a*log (a+(1-a)*x) - (1-a)*(x^a-1)
  have A := ha.1
  have Q := sub_pos.mpr ha.2
  have c : ContinuousOn f (Icc 0 1) := by
    refine (continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul continuousOn_id)).log ?_)).sub
      (continuousOn_const.mul ((continuous_id'.rpow_const (fun _ => Or.inr A.le)).continuousOn.sub
        continuousOn_const))
    intro x hx
    exact (add_pos_of_pos_of_nonneg A (mul_nonneg Q.le hx.1)).ne'
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (a*((1-a)/(a+(1-a)*x))-(1-a)*(a*x^(a-1))) x := by
    have l := hx.1
    simpa only [mul_one,one_mul,f,Pi.sub_def] using
      (((((hasDerivAt_id' x).const_mul (1-a)).const_add a).log (by positivity)).const_mul a).sub
        (((((hasDerivAt_id' x).rpow_const (p := a) (.inl l.ne')).sub_const 1)).const_mul (1-a))
  have m : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) c
    · rw [interior_Icc]; exact fun x hx => (d x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(d x hx).deriv]
    have l := hx.1
    have b := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) Q.le (by linarith)
    rw [add_sub_cancel] at b
    have e : (a+(1-a)*x)⁻¹ ≤ x^(a-1) := by
      rw [show a-1 = -(1-a) by ring,rpow_neg l.le]
      simpa only [one_div] using one_div_le_one_div_of_le (rpow_pos_of_pos l _) (by linarith : x^(1-a) ≤ a+(1-a)*x)
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left e (mul_pos A Q).le]
  have w := m hv (right_mem_Icc.mpr zero_le_one) hv.2
  have e : f 1 = 0 := by simp [f]
  rw [e] at w
  exact sub_nonneg.mp w

theorem reverse_exp (ha : a ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    exp ((1-a)*((v-1)*(1/a))) ≤ a+(1-a)*v^(1/a) := by
  have A := ha.1
  have l := hv.1
  have h := reverse_log ha (v := v^(1/a))
    ⟨by positivity,rpow_le_one l hv.2 (by positivity)⟩
  rw [← rpow_mul l,one_div,inv_mul_cancel₀ A.ne',rpow_one] at h
  rw [← mul_assoc,← div_eq_mul_one_div]
  have Q := sub_pos.mpr ha.2
  rw [← one_div] at h
  exact (le_log_iff_exp_le (by positivity)).mp ((div_le_iff₀ A).mpr (by linarith))

open Finset
variable {r : ℕ} {p x y : Fin r → ℝ}

theorem reverse_step (hp : Parameters p) (i : Fin r) (ht : a = 1-p i)
    (l : ∀ j, 0 ≤ y j) (u : ∀ j, y j ≤ x j)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (B : ∏ j ∈ univ.erase i, (x j)^(1/a) ≤ b)
    (C : ∀ m ∈ univ.erase i, ∏ j ∈ univ.erase i, (if j = m then y j else x j)^(1/a) ≤ c) :
    ∏ j ∈ univ.erase i, (p j*x j+(1-p j)*y j)^(1/a) ≤ a*b+(1-a)*c := by
  have ha : a ∈ Ioo (0:ℝ) 1 := ht.symm ▸ hp.omit i
  have A := ha.1
  have Q := sub_pos.mpr ha.2
  have x0 (j) := (l j).trans (u j)
  let S := univ.erase i
  have w : ∑ j ∈ S, (1-p j) = 1-a := by
    have e := (add_sum_erase univ (fun j => 1-p j) (mem_univ i)).trans hp.critical
    unfold S; linarith
  by_cases z : ∃ j ∈ S, x j = 0
  · obtain ⟨j,hj,e⟩ := z
    have d : y j = 0 := le_antisymm ((u j).trans e.le) (l j)
    rw [prod_eq_zero hj (by simp [e,d,zero_rpow (show a⁻¹ ≠ 0 by positivity)])]
    positivity
  push Not at z
  have pos j hj : 0 < x j := (x0 j).lt_of_ne (z j hj).symm
  have ne : S.Nonempty := by
    apply card_pos.mp
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; have := hp.rows; omega
  obtain ⟨m,hm,maxi⟩ := exists_max_image S (fun j => y j/x j) ne
  let v := y m/x m
  have v0 : v ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (l _) (x0 _), (div_le_one (pos m hm)).mpr (u m)⟩
  let W := ∏ j ∈ S, (x j)^(1/a)
  have W0 : 0 ≤ W := prod_nonneg fun j _ => rpow_nonneg (x0 _) _
  have V : W*v^(1/a) ≤ c := by
    have e (j) : (if j = m then y j else x j)^(1/a) =
        (x j)^(1/a)*(if j = m then v^(1/a) else 1) := by
      by_cases b : j = m
      · subst j
        simp only [ite_true]
        rw [← mul_rpow (x0 _) v0.1,show x m*v=y m from mul_div_cancel₀ _ (pos m hm).ne']
      simp [b]
    have d := C m hm
    change ∏ j ∈ S, _ ≤ c at d
    simpa only [e,prod_mul_distrib,prod_ite_eq',ite_eq_left hm] using d
  calc
    _ ≤ ∏ j ∈ S, (x j)^(1/a)*exp ((1-p j)*((v-1)*(1/a))) := by
      apply prod_le_prod₀
      · intro j _
        exact rpow_nonneg (add_nonneg (mul_nonneg (hp.valid j).1.le (x0 _))
          (mul_nonneg (hp.omit j).1.le (l j))) _
      intro j hj
      have r := (div_le_iff₀ (pos j hj)).mp (maxi j hj)
      have d : p j*x j+(1-p j)*y j ≤ x j * exp ((1-p j)*(v-1)) := by
        have g : y j ≤ v*x j := r
        linarith only [mul_le_mul_of_nonneg_left g (hp.omit j).1.le,
          mul_le_mul_of_nonneg_left (add_one_le_exp ((1-p j)*(v-1))) (x0 j)]
      rw [← mul_assoc (1-p j),Real.exp_mul,← mul_rpow (x0 _) (exp_pos _).le]
      exact rpow_le_rpow (add_nonneg (mul_nonneg (hp.valid j).1.le (x0 _))
        (mul_nonneg (hp.omit j).1.le (l j))) d (by positivity)
    _ = W * exp ((1-a)*((v-1)*(1/a))) := by rw [prod_mul_distrib,← Real.exp_sum,← sum_mul,w]
    _ ≤ _ := by
      have g := mul_le_mul_of_nonneg_left (reverse_exp ha v0) W0
      change W ≤ b at B
      linarith only [g,mul_le_mul_of_nonneg_left B A.le,mul_le_mul_of_nonneg_left V Q.le]

end Critical.Cert
