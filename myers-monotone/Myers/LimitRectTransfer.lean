module

public import Myers.LimitRectChecks
public import Myers.ContinuumBeta

@[expose] public section

namespace Myers.K7.Limit.Rect

theorem n_eq (o : Bool) (s : ℕ) : (n o s : ℝ) = nMin o s := rfl

theorem margin_eq (o : Bool) (s : ℕ) :
    (margin o s : ℝ) = 3*delta o s (nMin o s) := by
  rw [margin, Rat.cast_mul, ← error_ok, n_eq]; norm_num

theorem boundary_eq (o : Bool) (s : ℕ) :
    (boundary o s : ℝ) = 2 + (1-o.toNat : ℝ)/nMin o s := by
  unfold boundary
  push_cast
  rfl

variable {o : Bool} {s : ℕ} {L R M B q : ℚ} {z y : ℝ}
  (hs : 2 ≤ s) (H : Analytic o s)
include hs H

theorem one_ok {i j k : ℕ} (hl : (L:ℝ) ≤ z) (hr : z ≤ R)
    (h : oneCheck o s L R B i j k = true) :
    delta o s (nMin o s) + 2*(B:ℝ)*ellPlus o s (nMin o s) z ≤ A0 o s B z := by
  simp only [oneCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,h⟩ := h
  have a := encloses hs H ha
  have b := encloses hs H hb
  have c := encloses hs H hc
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, ← error_ok, n_eq] at h'
  have hp := plus_ok (o := o) (n := n o s) (a.left.trans (rt_mono s a.nonneg hl))
  rw [n_eq] at hp
  apply le_trans _ ((h'.trans (c.area_lo b)).trans (H.A_anti _ _ _ c.nonneg (a.nonneg.trans hl) hr))
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) c.nonneg))

theorem mono_ok {a b c d e f : ℕ}
    (hl : 0 ≤ (L:ℝ)) (hm : 0 ≤ (M:ℝ))
    (hz : (L:ℝ) ≤ z) (hz' : z ≤ R) (hy : (M:ℝ) ≤ y) (hy' : y ≤ B)
    (h : monoCheck o s L R M B q a b c d e f = true) : Result5 o s z y := by
  simp only [monoCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hq,hq',h⟩ := h
  refine Or.inr ⟨q,hq,hq',?_⟩
  have h1 := (encloses hs H ha).uHi
  have h2 := (encloses hs H hb).uLo
  have h3 := (encloses hs H hc).area_lo (encloses hs H hd)
  have h4 := (encloses hs H he).area_lo (encloses hs H hf)
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_add, margin_eq] at h'
  push_cast at h1 h2 h3 h4 h'
  have hq0 : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq1 : (q:ℝ) ≤ 1 := by exact_mod_cast hq'
  have hu := H.U_mono _ _ (show 0 ≤ z+2*y by linarith) (show z+2*y ≤ R+2*(B:ℝ) by linarith)
  refine (add_le_add (hu.trans h1) le_rfl).trans (h'.trans ?_)
  refine add_le_add (add_le_add (h2.trans ?_) (h3.trans ?_)) (h4.trans ?_)
  · exact H.U_mono _ _ (mul_nonneg (sub_nonneg.mpr hq1) hm)
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq1))
  · have hx := add_nonneg hl (mul_nonneg hq0 hm)
    exact (H.A_anti _ _ _ hx (hm.trans hy) hy').trans
      (H.A_mono _ _ _ hx (add_le_add hz (mul_le_mul_of_nonneg_left hy hq0)) (hm.trans hy))
  · have hx := mul_nonneg hq0 hm
    have hzy := add_nonneg (hl.trans hz) (hm.trans hy)
    exact (H.A_anti _ _ _ hx hzy (add_le_add hz' hy')).trans
      (H.A_mono _ _ _ hx (mul_le_mul_of_nonneg_left hy hq0) hzy)

theorem chord_ok {k₀ k₁ k₂ k₃ : Hints}
    (hl : 0 ≤ (L:ℝ)) (hm : 0 ≤ (M:ℝ))
    (hz : (L:ℝ) ≤ z) (hz' : z ≤ R) (hy : (M:ℝ) ≤ y) (hy' : y ≤ B)
    (h : chordCheck o s L R M B q k₀ k₁ k₂ k₃ = true) : Result5 o s z y := by
  let a := L+q*M
  let b := R+q*B
  let w := if a=b then 1 else b-a
  let c := (M+B)/2
  let d := (L+R+M+B)/2
  let e := (L+R+2*M+2*B)/2
  let ck := cornerCheck o s (margin o s) q w a b c d e
  change (decide (0 ≤ q ∧ q ≤ 1 ∧ 0 < w ∧ (w=b-a ∨ b=a) ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e) &&
    ck L M k₀ && ck R M k₁ && ck L B k₂ && ck R B k₃) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq,hq',hw,hww,hc,hd,he⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := h
  have cornerReal (u v : ℚ) (k : Hints) (h : ck u v k = true) :
      Corner (U0 o s) (A0 o s) (ell0 o s) (sigma0 o s) (3*delta o s (nMin o s))
        q w (L+(q:ℝ)*M) (R+(q:ℝ)*B) c d e u v := by
    have h' := corner_ok hs H (margin o s) q w a b c d e u v k h
    rw [margin_eq] at h'
    unfold a b at h'
    push_cast at h'
    exact h'
  refine Or.inr ⟨q,hq,hq',test4 H hl hz hz' hm hy hy' (by exact_mod_cast hq)
    (by exact_mod_cast hq') (by exact_mod_cast hc) (by exact_mod_cast hd)
    (by exact_mod_cast he) (by exact_mod_cast hw) ?_ (cornerReal _ _ _ h₀)
    (cornerReal _ _ _ h₁) (cornerReal _ _ _ h₂) (cornerReal _ _ _ h₃)⟩
  unfold a b at hww
  exact_mod_cast hww

end Myers.K7.Limit.Rect
