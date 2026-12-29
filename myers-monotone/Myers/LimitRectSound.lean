module

public import Myers.LimitRectTransfer

@[expose] public section

/-! Verification of the entire region, including its boundary. -/
namespace Myers.K7.Limit.Rect
variable {o : Bool} {s : ℕ} {L R M B : ℚ} {z y : ℝ}
  (hs : 2 ≤ s) (H : Analytic o s)
include hs H

theorem Line.sound (a : Line) (hl : (L:ℝ) ≤ z) (hr : z ≤ R)
    (h : Line.check o s a L R = true) :
    delta o s (nMin o s) + 2*(beta o s:ℝ)*ellPlus o s (nMin o s) z ≤ A0 o s (beta o s) z := by
  induction a generalizing L R with
  | one => exact one_ok hs H hl hr h
  | cut a b ia ib =>
    rw [Line.check, Bool.and_eq_true] at h
    rcases le_total z (((L+R)/2:ℚ):ℝ) with hz|hz
    · exact ia hl hz h.1
    · exact ib hz hr h.2

theorem Tree.sound (a : Tree)
    (ha : (alpha o s:ℝ) ≤ y+z) (he : rt s z + rt s y ≤ (boundary o s:ℝ))
    (hl : 0 ≤ (L:ℝ)) (hm : 0 ≤ (M:ℝ))
    (hz : (L:ℝ) ≤ z) (hz' : z ≤ R) (hy : (M:ℝ) ≤ y) (hy' : y ≤ B)
    (h : Tree.check o s a L R M B = true) : Result5 o s z y := by
  induction a generalizing L R M B with
  | empty =>
    rw [Tree.check,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ((Rat.cast_lt.mpr h).not_ge (hz.trans hz')).elim
    · exact ((Rat.cast_lt.mpr h).not_ge (hy.trans hy')).elim
  | out i j =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at h
    have ll := (encloses hs H h.1.1).left.trans (rt_mono s hl hz)
    have mm := (encloses hs H h.1.2).left.trans (rt_mono s hm hy)
    have hg := (Rat.cast_lt (K := ℝ)).mpr h.2
    rw [Rat.cast_add] at hg
    exact (hg.not_ge ((add_le_add ll mm).trans he)).elim
  | one i j k => exact Or.inl ⟨B,hy',one_ok hs H hz hz' (i := i) (j := j) (k := k) h⟩
  | mono =>
    rw [Tree.check] at h
    exact mono_ok hs H hl hm hz hz' hy hy' h
  | chord =>
    rw [Tree.check] at h
    exact chord_ok hs H hl hm hz hz' hy hy' h
  | x a b ia ib =>
    rw [Tree.check,Bool.and_eq_true] at h
    rcases le_total z (((L+R)/2:ℚ):ℝ) with hz₂|hz₂
    · exact ia hl hm hz hz₂ hy hy' h.1
    · exact ib (by push_cast; linarith) hm hz₂ hz' hy hy' h.2
  | y a b ia ib =>
    rw [Tree.check,Bool.and_eq_true] at h
    rcases le_total y (((M+B)/2:ℚ):ℝ) with hy₂|hy₂
    · exact ia hl hm hz hz' hy hy₂ h.1
    · exact ib hl (by push_cast; linarith) hz hz' hy₂ hy' h.2
  | trim a ia =>
    rw [Tree.check] at h
    apply ia _ _ _ hz' _ hy' h
    · push_cast; exact hl.trans (le_max_left _ _)
    · push_cast; exact hm.trans (le_max_left _ _)
    · push_cast; exact max_le hz (by linarith)
    · push_cast; exact max_le hy (by linarith)

theorem cap_ok {i : ℕ} (h : capCheck o s i B = true) :
    3+(2+(1-o.toNat : ℝ)/nMin o s-rt s 3)^s ≤ B := by
  simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi₀,h₂,h₂',hb⟩ := h
  have hu := (encloses hs H hi₀).right
  have hl := (encloses hs H hi₀).left
  have hu' : (hi i:ℝ) ≤ 2 := by exact_mod_cast h₂
  have hl' : (2:ℝ) ≤ boundary o s := by exact_mod_cast h₂'
  have hc := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hu hl hc
  rw [← boundary_eq]
  exact le_trans (add_le_add le_rfl (pow_le_pow_left₀
    (sub_nonneg.mpr ((hu.trans hu').trans hl')) (sub_le_sub_left hl _) s)) hc

theorem Book.sound (h : Book o s) : L4 o s ∧ L5 o s := by
  obtain ⟨B,⟨i,hb⟩,⟨a,ha⟩,⟨b,h⟩⟩ := h
  constructor
  · intro z hl hr
    exact Line.sound hs H a hl (by simpa using hr) ha
  · intro z y hl hr hm ha hy he
    rw [← boundary_eq] at he
    exact Tree.sound hs H b ha he (by simp) (by exact_mod_cast (beta_pos o s).le)
      (by simpa using hl) (by simpa using hr) hm (hy.trans (cap_ok hs H hb)) h

end Myers.K7.Limit.Rect
