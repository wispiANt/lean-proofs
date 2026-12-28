module

public import Joined.WindowHomogeneous.PairWeight

@[expose] public section

/-! A pair of fresh labels is nearly independent of the weighted score of the other
positions. The error carries the share of the marked positions and one factor `τ`. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]

/-- The mean over uniform arrangements. -/
noncomputable def arrMean (F : (Q ≃ L) → ℝ) : ℝ := (∑ p, F p)/Fintype.card (Q ≃ L)

section Linear
variable (F G : (Q ≃ L) → ℝ)

theorem arrMean_add : arrMean (fun p => F p+G p) = arrMean F+arrMean G := by
  unfold arrMean; rw [sum_add_distrib,add_div]

theorem arrMean_sub : arrMean (fun p => F p-G p) = arrMean F-arrMean G := by
  unfold arrMean; rw [sum_sub_distrib,sub_div]

theorem arrMean_mul (c : ℝ) : arrMean (fun p => c*F p) = c*arrMean F := by
  unfold arrMean; rw [← mul_sum,mul_div_assoc]

variable {F G}
theorem arrMean_mono (h : ∀ p, F p ≤ G p) : arrMean F ≤ arrMean G :=
  div_le_div_of_nonneg_right (sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

theorem arrMean_nonneg (h : ∀ p, 0 ≤ F p) : 0 ≤ arrMean F :=
  div_nonneg (sum_nonneg fun p _ => h p) (Nat.cast_nonneg _)

theorem abs_arrMean_le : |arrMean F| ≤ arrMean fun p => |F p| := by
  unfold arrMean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
end Linear

variable {e₁ e₂ : Q}

theorem sum_exchange_right (h : e₁ ≠ e₂) (q : L → L → ℝ) (F : (Q ≃ L) → ℝ) :
    (∑ p : Q ≃ L, ∑ p' : Q ≃ L, q (p' e₁) (p' e₂)*F p) =
      ∑ p : Q ≃ L, ∑ p' : Q ≃ L, q (p e₁) (p e₂)*F (p.trans (move e₁ e₂ p p')) := by
  have h₁ : (∑ p : Q ≃ L, ∑ p' : Q ≃ L, q (p' e₁) (p' e₂)*F p) =
      ∑ z : (Q ≃ L) × (Q ≃ L), q (z.2 e₁) (z.2 e₂)*F z.1 :=
    (Fintype.sum_prod_type fun z : (Q ≃ L) × (Q ≃ L) => q (z.2 e₁) (z.2 e₂)*F z.1).symm
  have h₂ : (∑ p : Q ≃ L, ∑ p' : Q ≃ L,
      q (p e₁) (p e₂)*F (p.trans (move e₁ e₂ p p'))) = ∑ z : (Q ≃ L) × (Q ≃ L),
      q (z.1 e₁) (z.1 e₂)*F (z.1.trans (move e₁ e₂ z.1 z.2)) :=
    (Fintype.sum_prod_type fun z : (Q ≃ L) × (Q ≃ L) =>
      q (z.1 e₁) (z.1 e₂)*F (z.1.trans (move e₁ e₂ z.1 z.2))).symm
  rw [h₁,h₂,← (exchange h).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have h₃ : ((exchange h) z).1 = z.1.trans (move e₁ e₂ z.1 z.2) := rfl
  have h₄ : ((exchange h) z).2 = z.2.trans (move e₁ e₂ z.1 z.2).symm := rfl
  rw [h₃,h₄,Equiv.trans_apply,Equiv.trans_apply,← move_fst h z.1 z.2,
    ← move_snd (e₁ := e₁) (e₂ := e₂) z.1 z.2,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable {S : Finset Q} {α β : ℕ → Q} {n : ℕ} {v : L → ℝ} {c τ : ℝ}

/-- A nonnegative function of the fresh labels decouples from above, at the cost of a
factor 3 and a slightly larger localization. -/
theorem decouple_upper (he : e₁ ≠ e₂) (h : Marked S α β n e₁ e₂) (hv : ∀ x, |v x| ≤ τ)
    (hc : 16*(|c| *τ) ≤ 1) (q : L → L → ℝ) (hq : ∀ x y, 0 ≤ q x y) (χ₁ χ₂ : ℝ → ℝ)
    (hχ₁ : ∀ u, 0 ≤ χ₁ u) (hχ : ∀ u u', |u'-u| ≤ 4*τ → χ₁ u' ≤ χ₂ u) [Nonempty L]
    [Nonempty (Q ≃ L)] :
    arrMean (fun p => q (p e₁) (p e₂)*(pairWeight v α β c n p*χ₁ (rowScore v S p))) ≤
      3*arrMean (fun p : Q ≃ L => q (p e₁) (p e₂))*
        arrMean (fun p => pairWeight v α β c n p*χ₂ (rowScore v S p)) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv (Classical.arbitrary L))
  have hP₀ : (0:ℝ) < Fintype.card (Q ≃ L) := by exact_mod_cast Fintype.card_pos
  have hr : 0 ≤ |c| *τ := mul_nonneg (abs_nonneg _) hτ
  have hw (p : Q ≃ L) : 0 < pairWeight v α β c n p := pairWeight_pos hv (by linarith) p
  have h₁ := sum_exchange he q (fun p : Q ≃ L => pairWeight v α β c n p*χ₁ (rowScore v S p))
  have h₂ : (∑ p, q (p e₁) (p e₂)*(pairWeight v α β c n p*χ₁ (rowScore v S p)))*
      (Fintype.card (Q ≃ L) : ℝ) = ∑ p : Q ≃ L, ∑ _p' : Q ≃ L,
        q (p e₁) (p e₂)*(pairWeight v α β c n p*χ₁ (rowScore v S p)) := by
    rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  have h₃ : 3*((∑ p : Q ≃ L, q (p e₁) (p e₂))*
      (∑ p, pairWeight v α β c n p*χ₂ (rowScore v S p))) = ∑ p : Q ≃ L, ∑ p' : Q ≃ L,
        q (p' e₁) (p' e₂)*(3*(pairWeight v α β c n p*χ₂ (rowScore v S p))) := by
    rw [sum_comm,sum_mul,mul_sum]
    exact sum_congr rfl fun p' _ => by
      rw [mul_sum,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h₄ : (∑ p, q (p e₁) (p e₂)*(pairWeight v α β c n p*χ₁ (rowScore v S p)))*
      (Fintype.card (Q ≃ L) : ℝ) ≤ 3*((∑ p : Q ≃ L, q (p e₁) (p e₂))*
        (∑ p, pairWeight v α β c n p*χ₂ (rowScore v S p))) := by
    rw [h₂,h₃]
    refine h₁.trans_le (sum_le_sum fun p _ => sum_le_sum fun p' _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hq _ _)
    have hU : |rowScore v S (p.trans (move e₁ e₂ p p'))-rowScore v S p| ≤ 4*τ := by
      refine (rowScore_move h hv p p').trans ?_
      have : scoreTouch S e₁ e₂ p p' ≤ 2 := sum_touch_le p p' S
      nlinarith
    calc _ ≤ (3*pairWeight v α β c n p)*χ₂ (rowScore v S p) :=
          mul_le_mul (pairWeight_move h hv hc p p').2 (hχ _ _ hU) (hχ₁ _)
            (mul_nonneg (by norm_num) (hw p).le)
      _ = _ := by ring
  unfold arrMean
  rw [div_le_iff₀ hP₀]
  refine ((le_div_iff₀ hP₀).mpr h₄).trans (le_of_eq ?_)
  field_simp

/-- The decoupling estimate. `χ₁`, `χ₂` localize the score. -/
theorem decouple (he : e₁ ≠ e₂) (h : Marked S α β n e₁ e₂) (hv : ∀ x, |v x| ≤ τ)
    (hc : 16*(|c| *τ) ≤ 1) (q : L → L → ℝ) (ψ χ₁ χ₂ : ℝ → ℝ) {B Λ : ℝ} (hB : 0 ≤ B)
    (hΛ : 0 ≤ Λ) (hχ₁ : ∀ u, 0 ≤ χ₁ u) (hψ : ∀ u, |ψ u| ≤ B*χ₁ u)
    (hψ' : ∀ u u', |u'-u| ≤ 4*τ → |ψ u'-ψ u| ≤ Λ*|u'-u| *χ₁ u)
    (hχ : ∀ u u', |u'-u| ≤ 4*τ → χ₁ u' ≤ χ₂ u) [Nonempty L] [Nonempty (Q ≃ L)] :
    |arrMean (fun p => q (p e₁) (p e₂)*(pairWeight v α β c n p*ψ (rowScore v S p)))-
        arrMean (fun p : Q ≃ L => q (p e₁) (p e₂))*
          arrMean (fun p => pairWeight v α β c n p*ψ (rowScore v S p))| ≤
      6*(S.card+2*n)/Fintype.card L*(16*(|c| *τ)*B+6*τ*Λ)*
        arrMean (fun p : Q ≃ L => |q (p e₁) (p e₂)|)*
        arrMean (fun p => pairWeight v α β c n p*χ₂ (rowScore v S p)) := by
  set P : ℝ := (Fintype.card (Q ≃ L) : ℝ) with hP
  set N : ℝ := (Fintype.card L : ℝ) with hN
  have hP₀ : 0 < P := by rw [hP]; exact_mod_cast Fintype.card_pos
  have hN₀ : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv (Classical.arbitrary L))
  have hr : 0 ≤ |c| *τ := mul_nonneg (abs_nonneg _) hτ
  set K : ℝ := 16*(|c| *τ)*B+6*τ*Λ with hK
  have hK₀ : 0 ≤ K := by positivity
  let w := pairWeight v α β c n
  let U := rowScore v S
  let F := fun p : Q ≃ L => w p*ψ (U p)
  let a := fun p : Q ≃ L => |q (p e₁) (p e₂)|
  let R := (range n).image α
  let R' := (range n).image β
  let tt := fun p p' : Q ≃ L => scoreTouch S e₁ e₂ p p'+pairTouch α β n e₁ e₂ p p'
  have hw (p : Q ≃ L) : 0 < w p := pairWeight_pos hv (by linarith) p
  have hU (p p' : Q ≃ L) : |U (p.trans (move e₁ e₂ p p'))-U p| ≤ 4*τ := by
    refine (rowScore_move h hv p p').trans ?_
    have : scoreTouch S e₁ e₂ p p' ≤ 2 := sum_touch_le p p' S
    nlinarith
  have step (p p' : Q ≃ L) : |F (p.trans (move e₁ e₂ p p'))-F p| ≤
      K*(w p*χ₁ (U p))*tt p p' := by
    obtain ⟨h₁,h₂⟩ := pairWeight_move h hv hc p p'
    have h₃ := hψ' _ _ (hU p p')
    have h₄ := rowScore_move h hv p p'
    have hs := scoreTouch_nonneg (S := S) (e₁ := e₁) (e₂ := e₂) p p'
    have ht := pairTouch_nonneg (α := α) (β := β) (n := n) (e₁ := e₁) (e₂ := e₂) p p'
    have hid : F (p.trans (move e₁ e₂ p p'))-F p =
        w (p.trans (move e₁ e₂ p p'))*(ψ (U (p.trans (move e₁ e₂ p p')))-ψ (U p))+
        (w (p.trans (move e₁ e₂ p p'))-w p)*ψ (U p) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (hw _)]
    have h₅ : |ψ (U (p.trans (move e₁ e₂ p p')))-ψ (U p)| ≤
        Λ*(2*τ*scoreTouch S e₁ e₂ p p')*χ₁ (U p) :=
      h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hΛ) (hχ₁ _))
    have h₆ := mul_le_mul h₂ h₅ (abs_nonneg _) (by linarith [hw p] : 0 ≤ 3*w p)
    have h₇ := mul_le_mul h₁ (hψ (U p)) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) ht) (hw p).le)
    refine (add_le_add h₆ h₇).trans ?_
    have hx : 0 ≤ w p*χ₁ (U p) := mul_nonneg (hw p).le (hχ₁ _)
    have h₈ : 0 ≤ 6*τ*Λ*(w p*χ₁ (U p))*pairTouch α β n e₁ e₂ p p' := by positivity
    have h₉ : 0 ≤ 16*(|c| *τ)*B*(w p*χ₁ (U p))*scoreTouch S e₁ e₂ p p' := by positivity
    simp only [hK,tt]
    nlinarith
  have avg (p : Q ≃ L) : ∑ p', tt p p' = 2*(S.card+2*n)/N*P := by
    have h₁ := sum_touch_average (e₁ := e₁) (e₂ := e₂) p S
    have h₂ := sum_touch_average (e₁ := e₁) (e₂ := e₂) p R
    have h₃ := sum_touch_average (e₁ := e₁) (e₂ := e₂) p R'
    have hR : (R.card : ℝ) = n := by
      rw [card_image_of_injOn h.injα,card_range]
    have hR' : (R'.card : ℝ) = n := by
      rw [card_image_of_injOn h.injβ,card_range]
    rw [hR] at h₂; rw [hR'] at h₃
    have h₄ : ∑ p', tt p p' = (∑ p' : Q ≃ L, ∑ t ∈ S, touch e₁ e₂ p p' t)+
        ((∑ p' : Q ≃ L, ∑ t ∈ R, touch e₁ e₂ p p' t)+
          ∑ p' : Q ≃ L, ∑ t ∈ R', touch e₁ e₂ p p' t) := by
      rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun p' _ => by
        simp only [tt]; rw [pairTouch_eq h]; rfl
    rw [h₄]
    field_simp
    linarith
  have hE₁ : (∑ p, q (p e₁) (p e₂)*F p)*P = ∑ p : Q ≃ L, ∑ _p' : Q ≃ L, q (p e₁) (p e₂)*F p := by
    rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  have hE₂ : (∑ p : Q ≃ L, q (p e₁) (p e₂))*(∑ p, F p) =
      ∑ p : Q ≃ L, ∑ p' : Q ≃ L, q (p' e₁) (p' e₂)*F p := by
    rw [mul_comm,sum_mul]
    exact sum_congr rfl fun p _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have hE₃ : (∑ p, a p*(w p*χ₁ (U p)))*P ≤ 3*((∑ p, a p)*(∑ p, w p*χ₂ (U p))) := by
    have h₁ := sum_exchange he (fun x y => |q x y|) (fun p : Q ≃ L => w p*χ₁ (U p))
    have h₂ : (∑ p, a p*(w p*χ₁ (U p)))*P =
        ∑ p : Q ≃ L, ∑ _p' : Q ≃ L, a p*(w p*χ₁ (U p)) := by
      rw [sum_mul]
      exact sum_congr rfl fun p _ => by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    have h₃ : 3*((∑ p, a p)*(∑ p, w p*χ₂ (U p))) =
        ∑ p : Q ≃ L, ∑ p' : Q ≃ L, a p'*(3*(w p*χ₂ (U p))) := by
      rw [sum_comm,sum_mul,mul_sum]
      exact sum_congr rfl fun p' _ => by
        rw [mul_sum,mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [h₂,h₃]
    refine h₁.trans_le (sum_le_sum fun p _ => sum_le_sum fun p' _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h₄ := (pairWeight_move h hv hc p p').2
    have h₅ := hχ _ _ (hU p p')
    calc _ ≤ (3*w p)*χ₂ (U p) := mul_le_mul h₄ h₅ (hχ₁ _) (by linarith [hw p])
      _ = _ := by ring
  have hD : |(∑ p, q (p e₁) (p e₂)*F p)*P-(∑ p : Q ≃ L, q (p e₁) (p e₂))*(∑ p, F p)| ≤
      K*(2*(S.card+2*n)/N)*((∑ p, a p*(w p*χ₁ (U p)))*P) := by
    rw [hE₁,hE₂,sum_exchange_right he,abs_sub_comm,← sum_sub_distrib]
    calc _ ≤ ∑ p, ∑ p', a p*(K*(w p*χ₁ (U p))*tt p p') := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p' _ => ?_)
          rw [← mul_sub,abs_mul]
          exact mul_le_mul_of_nonneg_left (step p p') (abs_nonneg _)
      _ = ∑ p, a p*(K*(w p*χ₁ (U p)))*(2*(S.card+2*n)/N*P) := by
          refine sum_congr rfl fun p _ => ?_
          rw [← avg p,mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_mul,mul_sum]
          exact sum_congr rfl fun _ _ => by ring
  have hfin := hD.trans (mul_le_mul_of_nonneg_left hE₃ (by positivity))
  have hl : arrMean (fun p => q (p e₁) (p e₂)*F p)-
      arrMean (fun p : Q ≃ L => q (p e₁) (p e₂))*arrMean F =
      ((∑ p, q (p e₁) (p e₂)*F p)*P-(∑ p : Q ≃ L, q (p e₁) (p e₂))*(∑ p, F p))/P^2 := by
    unfold arrMean; rw [← hP]; field_simp
  change |arrMean (fun p => q (p e₁) (p e₂)*F p)-
      arrMean (fun p : Q ≃ L => q (p e₁) (p e₂))*arrMean F| ≤
    _*arrMean a*arrMean (fun p => w p*χ₂ (U p))
  rw [hl,abs_div,abs_of_pos (by positivity : 0 < P^2),div_le_iff₀ (by positivity)]
  refine hfin.trans (le_of_eq ?_)
  unfold arrMean; rw [← hP]; field_simp; ring

end WindowHomogeneous
