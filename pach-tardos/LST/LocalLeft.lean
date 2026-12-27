module

public import LST.Survival
public import LST.Bands

@[expose] public section

namespace LST
noncomputable section
variable {p z x y u U α : ℝ} {K s i : ℕ}

/-- The part of the short-support bound used in sections 4 and 5.
At the far left only u = 1 occurs for nonempty sections. -/
def Envelope (p z : ℝ) (K s : ℕ) (x y : ℝ) : Prop :=
  ∀ i ≤ s, ∀ u : ℝ, 0 < u → u ≤ 1 → x = level p (K+s) i u →
    y * scale z u ≤ blend u (z^2 * V p z K s (s-i+1)) (V p z K s (s-i))

theorem low_zero (p : ℝ) (K s : ℕ) : low p K s 0 = H p (K+s) s := by simp [low]

theorem low_level (p : ℝ) (K : ℕ) (hi : i ≤ s) (u : ℝ) :
    level p (K+s) i u = blend u (low p K s (s-i+1)) (low p K s (s-i)) := by
  have e := low_step p K s (s-i)
  have e1 : low p K s (s-i) = H p (K+s) i := by
    simp [low,Nat.sub_sub_self hi]
  have e2 : leftAtom p K s (s-i) = atom p (K+s) i := by
    simp [leftAtom,Nat.sub_sub_self hi]
  rw [e1,e2] at e
  rw [level,blend,e1]
  linear_combination (1-u)*e

theorem gap_blend {X X' Y Y' t C ρ : ℝ}
    (hc : 0 < C) (ht : 0 < t) (ha : 0 < α)
    (hy : y*scale z u ≤ blend u (z^2*Y') Y) :
    blend u (localGap ρ α (X'/C) (Y'/C) (t*z^2)) (localGap ρ α (X/C) (Y/C) t) ≤
    localGap ρ α (blend u X' X / C) (y / C) (t*scale z u) := by
  have hm := mul_le_mul_of_nonneg_left hy (mul_pos ht ha).le
  unfold localGap scale blend at *
  field_simp
  linarith only [hm]

namespace Bias
variable (h : Bias p z K s) (r : Radicals)
include h

theorem left_index (hb : Band p z K s x U i u) (hx : x ≤ low p K s 0) : i ≤ s := by
  by_contra! hi
  rw [hb.height,low_zero] at hx
  exact (level_order h.pos h.unit hi hb.index hb.pos).not_ge hx

theorem left_weight (hb : Band p z K s x U i u) (hi : i ≤ s) :
    U = (z^2)^(s-i) * scale z u := by
  have hz := h.zpos
  apply mul_right_cancel₀ (by positivity : (z^2)^i ≠ 0)
  rw [hb.weight,mul_right_comm ((z^2)^(s-i)),← pow_add,Nat.sub_add_cancel hi]

theorem middle_weight : Weight p z K s (low p K s 0) 1 := by
  have hz := h.zpos
  simpa only [low_zero,div_self (by positivity : (z^2)^s ≠ 0)] using
    h.knot_weight (show s ≤ K+s by omega)

include r
theorem left_cost (hw : Weight p z K s x U) (hx : x ≤ low p K s 0)
    (hf : Envelope p z K s x y) (hα : 0 < α) :
    let g := localGap (rho p z K s) α (x / low p K s 0) (y / low p K s 0) U
    0 ≤ g ∧ (g = 0 → α = 1) := by
  obtain ⟨i,u,hb⟩ := hw
  have hi := h.left_index hb hx
  have hz := h.zpos
  have h1 := h.cost_knots r hα (s-i+1)
  have h2 := h.cost_knots r hα (s-i)
  dsimp only at h1 h2 ⊢
  rw [hb.height,low_level p K hi,h.left_weight hb hi]
  have hl := gap_blend (ρ := rho p z K s) (X := low p K s (s-i))
    (X' := low p K s (s-i+1)) h.Cpos (by positivity : 0 < (z^2)^(s-i))
    hα (hf i hi u hb.pos hb.le hb.height)
  rw [pow_succ] at h1
  have hn := mul_nonneg (sub_nonneg.mpr hb.le) h1.1
  have hp := mul_nonneg hb.pos.le h2.1
  unfold blend at hl ⊢
  exact ⟨(add_nonneg hn hp).trans hl, fun e => h2.2 (le_antisymm
    (by by_contra! hn'; linarith only [hl,hn,e,mul_pos hb.pos hn']) h2.1)⟩

theorem empty_cost {d : ℕ} (hy : y ≤ V p z K s (s+d+1)) (hα : 0 < α) :
    let g := localGap (rho p z K s) α (0 / low p K s 0) (y / low p K s 0)
      ((z^2)^(s+d+1))
    0 ≤ g ∧ (g = 0 → α = 1) := by
  have hk := h.cost_knots r hα (s+d+1)
  have he : low p K s (s+d+1) = 0 := by simp [low,not_le.mpr (by omega : s < s+d+1)]
  dsimp only at hk ⊢
  rw [he] at hk
  have hm := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy h.Cpos.le)
      hα.le) 1) (pow_nonneg (sq_nonneg z) (s+d+1))
  have hg := sub_le_sub hm (le_refl ((rho p z K s+(1-rho p z K s)*α)*(0 / low p K s 0 - α)))
  exact ⟨hk.1.trans hg,fun e => hk.2 (le_antisymm (hg.trans e.le) hk.1)⟩
end Bias
end
end LST
