module

public import LST.LocalLeft

@[expose] public section

namespace LST
noncomputable section
variable {p z x y u v U W α : ℝ} {K s i j d : ℕ}

namespace Bias
variable (h : Bias p z K s) (r : Radicals)
include h

theorem low_nn (d : ℕ) : 0 ≤ low p K s d := by
  unfold low
  split
  · have he := H_mono h.pos h.unit (Nat.zero_le (s-d)) (by omega : s-d ≤ K+s)
    rw [H_zero] at he
    exact le_trans (pow_pos h.pos _).le he
  · exact le_rfl

theorem R_weight (hb : Band p z K s x U (s+d+1) u) :
    U*(z^2)^(d+1) = scale z u := by
  have hz := h.zpos
  apply mul_left_cancel₀ (by positivity : (z^2)^s ≠ 0)
  rw [← hb.weight,Nat.add_assoc,pow_add]
  ring

theorem opposite (hb : Band p z K s x U (s+d+1) u) (hy : Weight p z K s y W)
    (hw : U*W ≤ 1) :
    scale z u*y ≤ blend u (z^2*low p K s d) (low p K s (d+1)) := by
  have hz := h.zpos
  have hs := (sq_nonneg z).trans_lt (h.scale_bounds hb.pos hb.le).1
  obtain ⟨j,v,hj⟩ := hy
  have powbd : scale z u * scale z v * (z^2)^s ≤ (z^2)^(d+1+j) := by
    rw [pow_add,← h.R_weight hb,mul_assoc, mul_comm (scale z v),← hj.weight]
    convert mul_le_mul_of_nonneg_right hw
      (by positivity : 0 ≤ (z^2)^(d+1)*(z^2)^j) using 1 <;> ring
  have hjd : d+j ≤ s := by
    by_contra! hgt
    have he : s+2 ≤ d+1+j := by omega
    have hc := pow_le_pow_of_le_one (sq_nonneg z) h.wlt.le he
    rw [pow_add _ s 2, sq (z^2)] at hc
    have hi := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (h.scale_bounds hj.pos hj.le).1 hs)
      (by positivity : 0 < (z^2)^s)
    have hi' := mul_lt_mul_of_pos_right (h.scale_bounds hb.pos hb.le).1
      (by positivity : 0 < z^2*(z^2)^s)
    linarith only [hc,hi,hi',powbd]
  rcases hjd.eq_or_lt with e|e
  · rw [show d+1+j = s+1 by omega,pow_succ] at powbd
    have he : scale z u*scale z v ≤ z^2 := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (z^2)^s)).mp
      rwa [mul_comm (z^2)]
    have hθ : scale z u*v ≤ (1-u)*z^2 := by
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr h.wlt)).mp
      unfold scale blend at *
      linarith only [he]
    have hj' : y = blend v (low p K s (d+1)) (low p K s d) := by
      rw [hj.height,low_level p K (by omega : j ≤ s), show s-j = d by omega]
    have hL : low p K s (d+1) ≤ low p K s d := by
      rw [low_step _ _ _ d]
      apply le_add_of_nonneg_left
      unfold leftAtom
      split
      · exact (atom_pos h.pos h.unit (by omega)).le
      · exact le_rfl
    rw [hj']
    have hmul := mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hL)
    unfold scale blend at *
    linarith only [hmul]
  · have hl : y ≤ low p K s (d+1) := by
      rw [hj.height,low,ite_eq_left (by omega : d+1 ≤ s)]
      exact (level_bounds h.pos h.unit hj.index hj.pos.le hj.le).2.trans
        (H_mono h.pos h.unit (by omega) (by omega))
    have hL : low p K s (d+1) ≤ low p K s d := by
      rw [low_step _ _ _ d]
      apply le_add_of_nonneg_left
      unfold leftAtom
      split
      · exact (atom_pos h.pos h.unit (by omega)).le
      · exact le_rfl
    have e1 := mul_le_mul_of_nonneg_left (hl.trans hL)
      (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg z))
    have e2 := mul_le_mul_of_nonneg_left hl hb.pos.le
    unfold scale blend
    linarith only [e1,e2]

theorem R_slope (hd : d ≤ K) :
    rho p z K s * (z^2)^d * (H p (K+s) (s+d) - low p K s 0) ≤
      (1-(z^2)^d) * low p K s 0 := by
  induction d with
  | zero => simp [low_zero]
  | succ d ih =>
    have e := (h.right_atom hd).le.trans (mul_le_of_le_one_right h.Dpos.le (Q_bounds K d).2)
    have hm := mul_le_mul_of_nonneg_left e h.rhopos.le
    have he : rho p z K s * baseAtom p K s = (1-z^2)*low p K s 0 :=
      div_mul_cancel₀ _ h.Dpos.ne'
    rw [he,pow_succ] at hm
    rw [pow_succ,← Nat.add_assoc,H_step]
    linarith only [hm,mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg z)]

theorem right_slope (hb : Band p z K s x U (s+d+1) u) :
    rho p z K s * (x/low p K s 0 - 1) ≤ U-1 := by
  have hz := h.zpos
  have hi := hb.index
  have e0 := h.R_slope (show d ≤ K by omega)
  have e1 := h.R_slope (show d+1 ≤ K by omega)
  rw [← Nat.add_assoc,H_step,pow_succ] at e1
  rw [hb.height,level_succ]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (z^2)^(d+1))).mp
  rw [sub_mul,h.R_weight hb,pow_succ]
  have hc := h.Cpos
  field_simp
  unfold scale blend
  linarith only [mul_le_mul_of_nonneg_left e0 (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg z)),
    mul_le_mul_of_nonneg_left e1 hb.pos.le]

include r
theorem mirror (hd : d < K) :
    (z^2)^(d+1)*(H p (K+s) (s+d+1)-low p K s 0) <
      low p K s 0 - low p K s (d+1) := by
  have he := (h.cost_knots r one_pos (d+1)).1
  have hc := h.Cpos
  unfold localGap at he
  field_simp at he
  have hz := h.zpos
  linarith only [he,mul_lt_mul_of_pos_left (h.right_lt hd)
    (by positivity : 0 < (z^2)^(d+1))]

theorem mirror_le (hd : d ≤ K) :
    (z^2)^d*(H p (K+s) (s+d)-low p K s 0) ≤ low p K s 0-low p K s d := by
  cases d with
  | zero => simp [low_zero]
  | succ d => exact (h.mirror r hd).le

theorem right_strict (hb : Band p z K s x U (s+d+1) u)
    (hl : scale z u*y ≤ blend u (z^2*low p K s d) (low p K s (d+1))) :
    x-low p K s 0 < U*(low p K s 0-y) := by
  have hz := h.zpos
  have hi := hb.index
  have e0 := h.mirror_le r (show d ≤ K by omega)
  have e1 := h.mirror r (show d < K by omega)
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (z^2)^(d+1))).mp
  rw [mul_right_comm U,h.R_weight hb,hb.height,level_succ,pow_succ]
  rw [H_step,pow_succ] at e1
  unfold scale blend at hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left e0 (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg z)),
    mul_lt_mul_of_pos_left e1 hb.pos]

theorem full_cost (hw : Weight p z K s x U)
    (hx : x ≤ low p K s 0 → Envelope p z K s x y)
    (hy : low p K s 0 < x → y = 0 ∨
      (∃ W, Weight p z K s y W ∧ y ≤ low p K s 0 ∧ Envelope p z K s y x))
    (hα : 0 < α) (ha : α ≤ 1) :
    let g := localGap (rho p z K s) α (x/low p K s 0) (y/low p K s 0) U
    0 ≤ g ∧ (g = 0 → α = 1 ∧ x/low p K s 0 ≤ 1) := by
  have hc := h.Cpos
  rcases le_or_gt x (low p K s 0) with hle|hgt
  · have e := h.left_cost r hw hle (hx hle) hα
    exact ⟨e.1,fun eq => ⟨e.2 eq,(div_le_one hc).mpr hle⟩⟩
  have hu := h.weight_pos hw
  obtain ⟨i,u,hb⟩ := hw
  have hi : s < i := by
    by_contra! e
    rw [hb.height,low_zero] at hgt
    exact hgt.not_ge ((level_bounds h.pos h.unit hb.index hb.pos.le hb.le).2.trans
      (H_mono h.pos h.unit e (by omega)))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ i by omega)
  rw [show i = s+d+1 by omega] at hb
  have he : x-low p K s 0 < U*(low p K s 0-y) := by
    rcases hy hgt with e|⟨W,hW,hy',hf⟩
    · apply h.right_strict r hb
      rw [e,mul_zero,blend]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb.le)
        (mul_nonneg (sq_nonneg z) (h.low_nn d))) (mul_nonneg hb.pos.le (h.low_nn _))
    rcases le_or_gt (U*W) 1 with hle|hlt
    · exact h.right_strict r hb (h.opposite hb hW hle)
    have he := (h.left_cost r hW hy' hf one_pos).1
    unfold localGap at he
    field_simp at he
    have hh : W*(x-low p K s 0) ≤ low p K s 0-y := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh hu.le,mul_lt_mul_of_pos_right hlt (sub_pos.mpr hgt)]
  have e1 : 0 < U*(1-y/low p K s 0)-(x/low p K s 0-1) := by
    field_simp
    linarith
  have hρ : 0 < 1-rho p z K s := by rw [← h.T_zero]; exact h.T_pos
  have e2 : 0 ≤ U-rho p z K s*(x/low p K s 0)-(1-rho p z K s)*α := by
    linarith only [h.right_slope hb,mul_nonneg hρ.le (sub_nonneg.mpr ha)]
  have hg : 0 < localGap (rho p z K s) α (x/low p K s 0) (y/low p K s 0) U := by
    unfold localGap
    linarith only [mul_pos hα e1,mul_nonneg (sub_nonneg.mpr ha) e2]
  exact ⟨hg.le,fun e => (hg.ne' e).elim⟩
end Bias
end
end LST
