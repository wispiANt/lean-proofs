module

public import FixedProof.LastTools.HypTail3

@[expose] public section

/-!
# The quantile coupling of the hypergeometric law with a normal variable (Lemma 12)
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

/-- The quantile function of the hypergeometric law: the least `a` with `Pr(Y ≤ a) ≥ u`. -/
noncomputable def qhyp (l k s : ℕ) (u : ℝ) : ℕ :=
  sInf {a : ℕ | u ≤ ∑ b ∈ range (a + 1), hyp l k s b}

lemma cdf_add_hT {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) (a : ℕ) :
    ∑ b ∈ range a, hyp l k s b + hT l k s a = 1 := by
  rcases le_or_gt a (s + 1) with h | h
  · have e : Icc a s = Ico a (s + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [hT, e, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) h, ← range_eq_Ico, sum_hyp hk hs]
  · have e : Icc a s = ∅ := Icc_eq_empty (by omega)
    rw [hT, e, sum_empty, add_zero, ← sum_hyp hk hs]
    refine (sum_subset (range_subset_range.2 h.le) fun b _ hb => ?_).symm
    exact hyp_eq_zero (by simp only [mem_range] at hb; omega)

lemma qhyp_mem {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) {u : ℝ} (hu : u ≤ 1) :
    u ≤ ∑ b ∈ range (qhyp l k s u + 1), hyp l k s b :=
  Nat.sInf_mem (s := {a : ℕ | u ≤ ∑ b ∈ range (a + 1), hyp l k s b})
    ⟨s, by rw [Set.mem_ofPred_eq, sum_hyp hk hs]; exact hu⟩

lemma qhyp_le {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) {u : ℝ} (hu : u ≤ 1) : qhyp l k s u ≤ s :=
  Nat.sInf_le (by rw [Set.mem_ofPred_eq, sum_hyp hk hs]; exact hu)

lemma qhyp_lt {l k s : ℕ} {u : ℝ} {a : ℕ} (ha : a < qhyp l k s u) :
    ∑ b ∈ range (a + 1), hyp l k s b < u := not_le.1 (Nat.notMem_of_lt_sInf ha)

/-- The two tail inequalities at the quantile of `Φ(z)`. -/
lemma qhyp_tail {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) (z : ℝ) :
    hT l k s (qhyp l k s (Phi z) + 1) ≤ Psi z ∧ Psi z ≤ hT l k s (qhyp l k s (Phi z)) := by
  constructor
  · have h1 := qhyp_mem hk hs (Phi_lt_one z).le
    have h2 := cdf_add_hT hk hs (qhyp l k s (Phi z) + 1)
    unfold Psi; linarith
  · have h2 := cdf_add_hT hk hs (qhyp l k s (Phi z))
    rcases Nat.eq_zero_or_pos (qhyp l k s (Phi z)) with h | h
    · rw [h] at h2 ⊢; simp at h2; rw [h2]; exact (Psi_lt_one z).le
    · have h1 := qhyp_lt (l := l) (k := k) (s := s) (u := Phi z) (a := qhyp l k s (Phi z) - 1) (by omega)
      rw [Nat.sub_add_cancel h] at h1
      unfold Psi; linarith

lemma hT_anti {l k s a b : ℕ} (h : a ≤ b) : hT l k s b ≤ hT l k s a :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left h) fun _ _ _ => hyp_nonneg _ _ _ _

/-- Reflection: unmarked instead of marked positions. -/
lemma hT_reflect {l k s a : ℕ} (hk : k ≤ l) (ha : a ≤ s) :
    hT l (l - k) s (s - a) = ∑ b ∈ range (a + 1), hyp l k s b := by
  unfold hT
  refine sum_bij' (fun b _ => s - b) (fun b _ => s - b) ?_ ?_ ?_ ?_ ?_
  · intro b hb; have := mem_Icc.1 hb; exact mem_range.2 (by omega)
  · intro b hb; have := mem_range.1 hb; exact mem_Icc.2 ⟨by omega, by omega⟩
  · intro b hb; have := mem_Icc.1 hb; omega
  · intro b hb; have := mem_range.1 hb; omega
  · intro b hb
    have := mem_Icc.1 hb
    have h1 := hyp_reflect (s := s) (k := s - b) hk (Nat.sub_le _ _)
    rw [Nat.sub_sub_self this.2] at h1; exact h1

namespace Bulk

variable {μ : ℝ} {l s k : ℕ} (h : Bulk μ l s k)

include h in
lemma cast_sub : ((l - k : ℕ) : ℝ) / l = 1 - k / l := by
  have := h.l_pos
  rw [Nat.cast_sub h.hk]; field_simp

include h in
lemma reflect : Bulk μ l s (l - k) where
  pos := h.pos
  le_one := h.le_one
  one_le := h.one_le
  hs := h.hs
  hk := Nat.sub_le _ _
  a1 := by rw [h.cast_sub]; exact h.a4
  a2 := by rw [h.cast_sub, sub_sub_cancel]; exact h.a3
  a3 := by rw [h.cast_sub]; exact h.a2
  a4 := by rw [h.cast_sub, sub_sub_cancel]; exact h.a1
  dk := by rw [h.cast_sub, sub_sub_cancel, mul_comm]; exact h.dk
  ds := h.ds

include h in
lemma bvar_reflect : bvar l s (l - k) = bvar l s k := by
  unfold bvar; rw [h.cast_sub]; ring

include h in
lemma ypos_reflect {a : ℕ} (ha : a ≤ s) : ypos l s (l - k) (s - a) = -ypos l s k a := by
  unfold ypos; rw [h.bvar_reflect, h.cast_sub, Nat.cast_sub ha]; ring

variable (hL : Large μ √l)
include h hL

lemma del_le_bet : 200 * del μ l ≤ 500 * bet μ l := by
  have hμ := h.pos
  have hq := h.q_pos
  unfold del bet
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have : 500 * (4 / μ ^ 2 / √l) * (μ * √l) = 2000 / μ := by field_simp; norm_num
  rw [this, le_div_iff₀ hμ]
  linarith [h.le_one]

/-- One-sided quantile estimate, above the mean. -/
lemma quantile_right {a : ℕ} {z : ℝ} (ha : 0 ≤ ypos l s k a) (h1 : hT l k s (a + 1) ≤ Psi z)
    (h2 : Psi z ≤ hT l k s a) (hz : |z| ≤ μ * (μ ^ 2 / 64) * √l / 128) :
    |ypos l s k a - z| ≤ (21 * bet μ l + 200 * del μ l) * (1 + z ^ 2) := by
  have hβ0 := h.bet_pos
  have hβ1 := h.bet_le hL
  have hβ2 := h.ten_bet hL
  have hδ0 := h.del_pos hL
  have hδ1 := h.del_le hL
  have hδ2 := h.del_le_bet hL
  have hq := h.q_pos
  have hμ := h.pos
  have hs := h.sd_pos
  have hη0 : 0 < 1 / √(bvar l s k) := by positivity
  have hηβ := h.step_le
  have hsucc := h.ypos_succ a
  set η := 1 / √(bvar l s k) with hη
  set R := μ * (μ ^ 2 / 64) * √l / 16 with hR
  have hR0 : 0 < R := by positivity
  have hβR : bet μ l * R ≤ 1 / 256 := by
    have e : bet μ l * R = μ / 256 := by unfold bet; rw [hR]; field_simp; norm_num
    rw [e]; linarith [h.le_one]
  have hz' := abs_le.1 hz
  have hzR : μ * (μ ^ 2 / 64) * √l / 128 = R / 8 := by rw [hR]; ring
  rw [hzR] at hz'
  have hβR2 : 10 * bet μ l ≤ R / 4096 := by rw [hR]; linarith
  set β := bet μ l with hβ
  set δ := del μ l with hδ
  -- on the inner window
  have low : ∀ b : ℕ, 0 ≤ ypos l s k b → ypos l s k b ≤ R → Psi z ≤ hT l k s b →
      ypos l s k b - β * ypos l s k b ^ 2 - (10 * β + 60 * δ) ≤ z := by
    intro b hb hbR hzb
    have := le_of_Psi_le (hzb.trans (h.hT_le hL hb hbR))
    unfold bendL at this; linarith
  have sq_le : ∀ y, 0 ≤ y → y ≤ R → β * y ^ 2 ≤ 1 / 256 * y := by
    intro y hy hyR
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hyR hβ0.le).trans hβR) hy
  have hyR : ypos l s k a ≤ R := by
    by_contra hc
    have hc := not_le.1 hc
    have h0 : 0 ≤ (s : ℝ) * (k / l) := by positivity
    set b := ⌊(s : ℝ) * (k / l) + √(bvar l s k) * R⌋₊ with hb
    have hb1 : (b : ℝ) ≤ s * (k / l) + √(bvar l s k) * R := Nat.floor_le (by positivity)
    have hb2 := Nat.lt_floor_add_one ((s : ℝ) * (k / l) + √(bvar l s k) * R)
    rw [← hb] at hb2
    have hbR : ypos l s k b ≤ R := by
      unfold ypos; rw [div_le_iff₀ hs]; linarith
    have hbR2 : R - η ≤ ypos l s k b := by
      have : R ≤ ypos l s k (b + 1) := by
        unfold ypos; rw [le_div_iff₀ hs]; push_cast; linarith
      rw [h.ypos_succ, ← hη] at this; linarith
    have hba : b ≤ a := by
      have : (a : ℝ) - s * (k / l) = ypos l s k a * √(bvar l s k) := by
        unfold ypos; field_simp
      have h3 : √(bvar l s k) * R < ypos l s k a * √(bvar l s k) := by
        rw [mul_comm]; exact mul_lt_mul_of_pos_right hc hs
      exact_mod_cast (by linarith : (b : ℝ) ≤ a)
    have hb0 : 0 ≤ ypos l s k b := by linarith
    have h4 := low b hb0 hbR (h2.trans (hT_anti hba))
    have h5 := sq_le _ hb0 hbR
    linarith [hz'.2]
  have g1 := low a ha hyR h2
  have g2 := sq_le _ ha hyR
  set y := ypos l s k a with hy
  -- the position is controlled by `z`
  have hy2 : y ^ 2 ≤ 4 * (1 + z ^ 2) := by
    have h3 : y ≤ 256 / 255 * |z| + 256 / 255 * (5 / 4) := by linarith [le_abs_self z]
    have h4 := pow_le_pow_left₀ ha h3 2
    refine h4.trans ?_
    rw [← sq_abs z]
    nlinarith [sq_nonneg (|z| - 5 / 4)]
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hE : 0 ≤ (10 * β + 200 * δ) * z ^ 2 := by positivity
  have hβz : 0 ≤ β * z ^ 2 := by positivity
  have hβy : β * y ^ 2 ≤ β * (4 * (1 + z ^ 2)) := mul_le_mul_of_nonneg_left hy2 hβ0.le
  have hδz : 0 ≤ δ * z ^ 2 := by positivity
  rw [abs_le]
  constructor
  · -- `z ≤ y + …`
    rcases le_or_gt (y + η) R with hc | hc
    · have hy' : 0 ≤ y + η := by positivity
      have h3 := h.le_hT hL (a := a + 1) (by rw [hsucc]; exact hy') (by rw [hsucc]; exact hc)
      have h4 := le_of_Psi_le (h3.trans h1)
      rw [hsucc] at h4
      unfold bendU at h4
      have h5 : β * (y + η) ^ 2 ≤ 2 * (β * y ^ 2) + 2 * β := by
        have h6 : η ^ 2 ≤ 1 := by
          have : η ≤ 1 := by linarith
          nlinarith
        have : (y + η) ^ 2 ≤ 2 * y ^ 2 + 2 := by nlinarith [sq_nonneg (y - η)]
        calc _ ≤ β * (2 * y ^ 2 + 2) := mul_le_mul_of_nonneg_left this hβ0.le
          _ = _ := by ring
      linarith
    · have : z ≤ y := by linarith [hz'.2]
      have : 0 ≤ (21 * β + 200 * δ) * (1 + z ^ 2) := by positivity
      linarith
  · linarith

/-- Lemma 12 in the bulk. -/
theorem quantile {z : ℝ} (hz : |z| ≤ μ * (μ ^ 2 / 64) * √l / 128) :
    |(qhyp l k s (Phi z) : ℝ) - s * (k / l) - √(bvar l s k) * z| ≤
      (84 / μ ^ 2 + 2000 / μ) * (1 + z ^ 2) := by
  have hs := h.sd_pos
  have hq := h.q_pos
  have hμ := h.pos
  obtain ⟨t1, t2⟩ := qhyp_tail h.hk h.hs z
  have has := qhyp_le h.hk h.hs (Phi_lt_one z).le
  set a := qhyp l k s (Phi z) with ha
  have key : |ypos l s k a - z| ≤ (21 * bet μ l + 200 * del μ l) * (1 + z ^ 2) := by
    rcases le_total 0 (ypos l s k a) with h0 | h0
    · exact h.quantile_right hL h0 t1 t2 hz
    · have hr := h.reflect
      have hy := h.ypos_reflect has
      have := hr.quantile_right hL (a := s - a) (z := -z) (by rw [hy]; linarith) ?_ ?_
        (by rwa [abs_neg])
      · rw [hy, neg_sq] at this
        rwa [show -ypos l s k a - -z = -(ypos l s k a - z) by ring, abs_neg] at this
      · rw [Psi_neg]
        rcases Nat.eq_zero_or_pos a with h1 | h1
        · rw [h1, hT, Icc_eq_empty (by omega), sum_empty]; exact Phi_nonneg z
        · have h2 := hT_reflect (l := l) (k := k) (s := s) (a := a - 1) h.hk (by omega)
          rw [show s - (a - 1) = s - a + 1 by omega] at h2
          rw [h2]; exact (qhyp_lt (by omega)).le
      · rw [Psi_neg, hT_reflect h.hk has]; exact qhyp_mem h.hk h.hs (Phi_lt_one z).le
  have e : (a : ℝ) - s * (k / l) - √(bvar l s k) * z = √(bvar l s k) * (ypos l s k a - z) := by
    unfold ypos; field_simp
  have e2 : √(l : ℝ) * (21 * bet μ l + 200 * del μ l) = 84 / μ ^ 2 + 2000 / μ := by
    unfold bet del; field_simp; ring
  rw [e, abs_mul, abs_of_pos hs, ← e2, mul_assoc]
  exact mul_le_mul h.sd_le key (abs_nonneg _) hq.le

end Bulk

end LastTools
