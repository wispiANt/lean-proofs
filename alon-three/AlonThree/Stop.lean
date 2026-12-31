module

public import AlonThree.Result
public import AlonThree.Terminal
public import AlonThree.RiseFrameSize

@[expose] public section

namespace AlonThree.Plan
open Finset Real Stage Rise Nested.Numbers

variable {c p : ℝ} {b C D E v y n : ℕ}

/-- The terminal union bound has room for every copy and the entire
remaining failure exponent, including the rounding error in the height. -/
theorem stop_estimate (D E : ℕ) (hv : 256 ≤ v) (height : v^8 ≤ y) (last : y ≤ v^10)
    {q m : ℕ} (hq : q ≤ 2^(y+1)) (hm : m ≤ 2^(y+1)) :
    q * (1 / (2:ℝ)^(v*(omitCount v/4))) ≤ exp (-(m:ℝ) / 2^(z D E v y)) := by
  let k := (2:ℕ)^(2*v+3)
  have hy : y ≤ k := last.trans ((Nat.pow_le_pow_right (by omega : 0 < v)
    (by decide : 10 ≤ 16)).trans ((power16 v hv).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))
  have hk : k*16 ≤ omitCount v := by
    unfold k omitCount
    rw [show (16:ℕ) = 2^4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have paid : y+1+2*k ≤ v*(omitCount v/4) := by
    have h : 0 < k := by unfold k; positivity
    exact le_trans (by omega : y+1+2*k ≤ omitCount v/4)
      (Nat.le_mul_of_pos_left _ (by omega))
  have one : exp 1 ≤ 2^2 := by
    have H := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |(1:ℝ)| ≤ 1 by simp))).2
    norm_num at H
    linarith
  have ek : exp (k:ℝ) ≤ 2^(2*k) := by
    rw [pow_mul, ← mul_one (k:ℝ), exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le one _
  have cost : (m:ℝ) / 2^(z D E v y) ≤ k := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show m ≤ k * 2^(z D E v y) from by
      unfold k
      rw [← pow_add,show 2*v+3+z D E v y = y+1 by
        have := z_stop D E (by omega) height last
        omega]
      exact hm)
  rw [neg_div]
  refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg cost))
  rw [exp_neg, ← one_div, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (exp_pos _), one_mul]
  exact (mul_le_mul (show (q:ℝ) ≤ 2^(y+1) by exact_mod_cast hq) ek
    (exp_pos _).le (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) paid)

/-- Stop the descent with as many disjoint copies of the open rise as fit. -/
theorem stop {a : Stage c v} (r : Stage.Step b C a) (h : a.Survives b p)
    (hn : Window v y n) (height : v^8 ≤ y) (last : y ≤ v^10) (hc : c ≤ 1)
    (large : Large (2*b) C D E v) :
    Nonempty (Result a p (slotRate b v) y n (z D E v y)) := by
  have hv := large.pos
  have room : C*v ≤ y-v := by
    have hC := (Nat.le_self_pow (by decide : 20 ≠ 0) C).trans large.c
    have h1 := Nat.mul_le_mul_right v hC
    have h2 := Nat.mul_le_mul_left (v*v) (by omega : 2 ≤ v)
    have h3 : v^3 ≤ y := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 8)).trans height
    rw [pow_succ, pow_two] at h3
    have h4 := Nat.le_mul_of_pos_left v (by omega : 0 < v)
    omega
  let N := Fintype.card (Sites b v a.V)
  let d := (units v)^b
  let s := (units v - omitCount v)*(d*a.s)
  have small : N ≤ slack v y := r.bound.trans
    (Nat.pow_le_pow_right (by decide) (r.fit.trans room))
  have pos : 0 < N := lt_of_lt_of_le (by decide : 0 < 32) r.next.wide
  have dense : c * N < (s:ℝ) := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg N))
    r.next.density
  have cap : s ≤ N := by
    obtain ⟨I, hi, _⟩ := r.block.select ∅ r.block.good_empty ∅ (by simp) 0
    exact hi.card_eq.symm.le.trans (card_le_univ I)
  obtain ⟨_,fit⟩ := terminal hc hn pos small cap dense
  let q := n/N
  obtain ⟨S,mark,T,hs,hl,_,_⟩ := r.realized
  let X := Outer S d a.V
  let P := Slot S d
  let col : X → Fin 3 := fun x => a.A.color x.val.2.2
  have size : Fintype.card (Frame.Site X P a.V) = N := by
    have sub := card_le_univ S
    simp only [Frame.Site,X,P,Fintype.card_sum,Fintype.card_sigma,sum_const,card_univ,
      smul_eq_mul,outer_card,slot_card,N,sites_card]
    rw [mul_assoc,mul_assoc,← add_mul,Nat.add_sub_of_le sub,Fintype.card_fin]
  have total := (Terminal.size X P a.V q).2.2.trans (congrArg (q * ·) size)
  have count : Fintype.card (Fin q × X) * 2^v = q*N := by
    rw [(Terminal.size X P a.V q).1,show Fintype.card X = _ from outer_card S d a.V,
      hs,show N = _ from sites_card (b := b) a]
    unfold d units
    rw [show 16*v = 15*v+v by omega, pow_add]
    ac_rfl
  obtain ⟨joint,K,hk,good⟩ := Terminal.rise_risk h q S mark T hl
  obtain ⟨proper,contact⟩ := Terminal.proper (frame a.A T) q col a.A.color
    (fun _ _ e => outer_proper a.A T e) (fun _ _ _ e => contact_proper a.A T e)
  refine ⟨⟨Fin q × X,Fin q × P,Terminal.copies (frame a.A T) q,fun x => col x.2,q*s,
    proper,contact,Terminal.balanced q col (outer_balanced a.A S d),?_,?_,?_,?_,
    joint,K,?_,good⟩⟩
  · apply Terminal.cap
    simpa only [Fintype.card_fin] using frame_cap a.A T
  · rw [total]
    exact fit
  · rw [total,← count]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [total,← count]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [total]
    exact hk.trans (stop_estimate D E (by omega) height last
      ((Nat.div_le_self _ _).trans hn.high.le) (fit.upper.trans hn.high.le))

end AlonThree.Plan
