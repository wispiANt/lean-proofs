module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Joined.PermutationExchange

@[expose] public section

open Finset WindowCompare
namespace WindowMerge
noncomputable section

private theorem tilt_step_error (x d t τ : ℝ) (hτ : 0 ≤ τ)
    (hd : |d| ≤ 2*τ) (hx : |x| ≤ 4*|t| *τ) (ht : 4*|t| *τ ≤ 1) :
    |Real.exp x*d*(1-Real.exp (-(t*d)))-t*d^2| ≤ 14*t^2*τ*d^2 := by
  have hy : |-(t*d)| ≤ 1 := by
    rw [abs_neg,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg t),mul_nonneg (abs_nonneg t) hτ]
  have he : |Real.exp x-1| ≤ 8*|t| *τ := by
    have H := Real.abs_exp_sub_one_sub_id_le (hx.trans ht)
    apply abs_le.mpr
    have h1 := abs_le.mp H
    have h2 := abs_le.mp hx
    have h3 : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    constructor <;> linarith
  have he' : |Real.exp x| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [le_abs_self (Real.exp x-1)]
  rw [show Real.exp x*d*(1-Real.exp (-(t*d)))-t*d^2 =
    -(Real.exp x*d*(Real.exp (-(t*d))-1- -(t*d)))+(Real.exp x-1)*t*d^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
  refine (add_le_add (mul_le_mul (mul_le_mul he' hd (abs_nonneg _) (by norm_num))
    (Real.abs_exp_sub_one_sub_id_le hy) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (sq_nonneg _))).trans ?_
  rw [show 8*|t| *τ*|t| = 8*|t|^2*τ by ring,sq_abs]
  exact le_of_eq (by ring)

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem slot_change (a v : α → ℝ) (τ : ℝ) (hv : ∀ i, |v i| ≤ τ)
    (ha : ∀ i j, |a i-a j| ≤ 1) (p : Equiv.Perm α) (i j : α) :
    |permutationScore a v ((Equiv.swap i j).trans p)-permutationScore a v p| ≤ 2*τ := by
  rw [abs_sub_comm,show permutationScore a v p-permutationScore a v ((Equiv.swap i j).trans p) =
    (a i-a j)*(v (p i)-v (p j)) from permutation_score_step a v (p,i,j),abs_mul]
  exact (mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _)).trans (by
    rw [one_mul]; linarith [abs_sub (v (p i)) (v (p j)),hv (p i),hv (p j)])

private theorem compare_slots (a v : α → ℝ) (τ t w : ℝ) (hv : ∀ i, |v i| ≤ τ)
    (ha : ∀ i j, |a i-a j| ≤ 1) (hτ : 0 ≤ τ) (ht : 4*|t| *τ ≤ 1) (hw : 0 ≤ w)
    (i j k l : α) (hij : a i-a j = 1) (hkl : k ≠ l) :
    let W (p : Equiv.Perm α) := w*Real.exp (t*permutationScore a v p)
    let H := ∑ p : Equiv.Perm α, W p*(v (p k)-v (p l))^2
    |2*(∑ p : Equiv.Perm α, W p*(v (p i)-v (p j)))-t*H| ≤ 14*t^2*τ*H := by
  intro W H
  let D (p : Equiv.Perm α) := v (p i)-v (p j)
  let F (p : Equiv.Perm α) := W p*D p*(1-Real.exp (-(t*D p)))
  let e (r : Equiv.Perm α) := Equiv.equivCongr r.symm (Equiv.refl α)
  have he (r p : Equiv.Perm α) : e r p = r.trans p := by ext; rfl
  have hf : 2*(∑ p, W p*D p) = ∑ p, F p := by
    have hr : (∑ p, W p*D p) = ∑ p, W p*Real.exp (-(t*D p))*(-D p) := by
      refine (Equiv.sum_comp (e (Equiv.swap i j)) (fun p => W p*D p)).symm.trans ?_
      apply sum_congr rfl
      intro p _
      rw [he]
      have hs : permutationScore a v p-permutationScore a v ((Equiv.swap i j).trans p) =
          (a i-a j)*D p := permutation_score_step a v (p,i,j)
      rw [hij,one_mul] at hs
      have hd : D ((Equiv.swap i j).trans p) = -D p := by simp [D]
      unfold W
      rw [hd,mul_assoc w _ (Real.exp (-(t*D p))),← Real.exp_add,show t*permutationScore a v p+ -(t*D p) =
        t*permutationScore a v ((Equiv.swap i j).trans p) by rw [← hs]; ring]
    rw [two_mul]
    conv_lhs => rhs; rw [hr]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold F; ring
  let r := Equiv.swap i k
  let s := Equiv.swap (r j) l
  have hi : i ≠ j := by intro h; subst j; simp at hij
  have hr : r i = k := Equiv.swap_apply_left _ _
  have hs : s k = k := Equiv.swap_apply_of_ne_of_ne
    (by rw [← hr]; exact r.injective.ne hi) hkl
  rw [hf,← Equiv.sum_comp (e (r.trans s)) F]
  unfold H
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  rw [he]
  let x := t*(permutationScore a v ((r.trans s).trans p)-permutationScore a v p)
  let d := v (p k)-v (p l)
  have hx : |x| ≤ 4*|t| *τ := by
    unfold x
    rw [abs_mul]
    have hh := abs_sub_le (permutationScore a v (r.trans (s.trans p)))
      (permutationScore a v (s.trans p)) (permutationScore a v p)
    have hb : |permutationScore a v ((r.trans s).trans p)-permutationScore a v p| ≤ 4*τ :=
      hh.trans (by linarith [slot_change a v τ hv ha (s.trans p) i k,
        slot_change a v τ hv ha p (r j) l])
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring)
  have hd : |d| ≤ 2*τ := by unfold d; linarith [abs_sub (v (p k)) (v (p l)),hv (p k),hv (p l)]
  have hD : D ((r.trans s).trans p) = d := by
    simp only [D,Equiv.trans_apply,hr,hs,show s (r j) = l from Equiv.swap_apply_left _ _,d]
  have hW : W ((r.trans s).trans p) = W p*Real.exp x := by
    unfold W x
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  unfold F
  rw [hD,hW]
  have hp : 0 ≤ W p := by unfold W; positivity
  convert mul_le_mul_of_nonneg_left (tilt_step_error x d t τ hτ hd hx ht) hp using 1
  · rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp]
    unfold d
    congr 1
    ring
  · unfold d; ring

theorem slot_tilt_mean (a v : α → ℝ) (τ t w : ℝ) (hv : ∀ i, |v i| ≤ τ)
    (ha : ∀ i j, |a i-a j| ≤ 1) (hτ : 0 ≤ τ) (ht : 4*|t| *τ ≤ 1) (hw : 0 ≤ w)
    (hz : ∑ i, v i = 0) (hN : 1 < Fintype.card α) (i j : α) (hij : a i-a j = 1) :
    let W (p : Equiv.Perm α) := w*Real.exp (t*permutationScore a v p)
    let A := (∑ p, W p)*(∑ i, v i^2)/((Fintype.card α:ℝ)-1)
    |(∑ p : Equiv.Perm α, W p*(v (p i)-v (p j)))-t*A| ≤ 14*t^2*τ*A := by
  intro W A
  let H (k l : α) := ∑ p : Equiv.Perm α, W p*(v (p k)-v (p l))^2
  let N : ℝ := Fintype.card α
  let U (k : α) := univ.erase k
  let X := ∑ p : Equiv.Perm α, W p*(v (p i)-v (p j))
  have hn : 1 < N := by unfold N; exact_mod_cast hN
  have hc (k : α) : ((U k).card:ℝ) = N-1 := by
    unfold U N
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega),Nat.cast_one]
  have hh : (∑ k, ∑ l ∈ U k, H k l) = 2*N*(N-1)*A := by
    have hu (k : α) : ∑ l ∈ U k, H k l = ∑ l, H k l := by
      rw [← sum_erase_add univ (H k) (mem_univ k),show H k k = 0 by simp [H],add_zero]
    simp_rw [hu,H]
    have hp (p : Equiv.Perm α) : (∑ k, ∑ l, (v (p k)-v (p l))^2) = 2*N*(∑ i,v i^2) := by
      have h1 := (Equiv.sum_comp p v).trans hz
      have h2 : (∑ k,v (p k)^2) = ∑ k,v k^2 := Equiv.sum_comp p (fun i => v i^2)
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,h1,h2,sum_const,
        card_univ,nsmul_eq_mul,mul_zero,sub_zero,← Finset.mul_sum]
      unfold N
      ring
    simp_rw [show ∀ k, (∑ l, ∑ p : Equiv.Perm α, W p*(v (p k)-v (p l))^2) =
      ∑ p : Equiv.Perm α, ∑ l, W p*(v (p k)-v (p l))^2 from fun _ => sum_comm]
    rw [sum_comm]
    simp_rw [← mul_sum,hp,← sum_mul]
    change _ = 2*N*(N-1)*((∑ p,W p)*(∑ i,v i^2)/(N-1))
    field_simp [show N-1 ≠ 0 by linarith]
  have hb : |∑ k, ∑ l ∈ U k, (2*X-t*H k l)| ≤ ∑ k, ∑ l ∈ U k, 14*t^2*τ*H k l := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_))
    exact compare_slots a v τ t w hv ha hτ ht hw i j k l hij (mem_erase.mp hl).1.symm
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,← mul_sum,hh,card_univ] at hb
  change |N*((N-1)*(2*X))-t*(2*N*(N-1)*A)| ≤ _ at hb
  rw [show N*((N-1)*(2*X))-t*(2*N*(N-1)*A) = 2*N*(N-1)*(X-t*A) by ring,
    abs_mul,abs_of_pos (show 0 < 2*N*(N-1) by bound)] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 2*N*(N-1) by bound)
  exact hb.trans_eq (by ring)

end
end WindowMerge
