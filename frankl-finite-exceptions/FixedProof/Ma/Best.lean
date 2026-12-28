module

public import FixedProof.Ma.Unimodal

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 2.1 and (2.4), conclusions. -/
open Finset
namespace Ma
variable {n d m p r t s i j : ℕ}

theorem Par.step (_h : Par r t n d) (hs : 1 ≤ s) (hm : t + r * s ≤ n) :
    bs r t n d s + lossAt r t n d s = bs r t n d (s - 1) + gain r t n d s := bs_step hs hm

theorem Par.gain_pos (h : Par r t n d) (hs : 1 ≤ s) (hf : 0 < wt n d (t + r * s) s) : 0 < gain r t n d s :=
  Nat.mul_pos hf (Nat.choose_pos (h.le_p hs))

theorem two_mul_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]

/-- `C(p,s) s = C(p,s-1) D` with `D = p - s + 1` -/
theorem row (hs : 1 ≤ s) (p : ℕ) : p.choose s * s = p.choose (s - 1) * (p - (s - 1)) := by
  have := Nat.choose_succ_right_eq p (s - 1)
  rwa [show s - 1 + 1 = s by omega] at this

/-- the first term of the loss -/
theorem loss_ge (hr : 3 ≤ r) (hs : 1 ≤ s) : r.choose 2 * wt n d (t + r * s) (s + 1) * (t + r * (s - 1)).choose (s - 1) ≤ lossAt r t n d s := by
  refine le_trans ?_ (single_le_sum (f := fun j => cc r (wt n d (t + r * s)) s j * (t + r * (s - 1)).choose (s - j))
    (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hs⟩))
  refine Nat.mul_le_mul_right _ ?_
  refine le_trans ?_ (single_le_sum (f := fun l => r.choose l * wt n d (t + r * s) (s + l - 1))
    (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 ∈ Icc (1 + 1) r))
  exact le_of_eq rfl

/-- Ma: if `t ≤ r - 1` then `γ > 1` at every step. -/
theorem Par.small_t (h : Par r t n d) (ht : t < r) (hs : 1 ≤ s) (hm : t + r * s ≤ n) (hf : 0 < wt n d (t + r * s) s) :
    gain r t n d s < lossAt r t n d s := by
  refine lt_of_lt_of_le ?_ (loss_ge h.hr hs)
  have h1 := h.wt_le hm le_rfl (by omega) hs
  have hr := h.hr
  have h2 := row hs (t + r * (s - 1))
  have hp := h.le_p hs
  have h3 : t + r * (s - 1) - (s - 1) ≤ (r - 1) * s := by
    obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (b + 1) * s = b * s + s := by ring
    have e2 : b * (s + 1) = b * s + b := by ring
    omega
  have h4 : (t + r * (s - 1)).choose s ≤ (t + r * (s - 1)).choose (s - 1) * (r - 1) := by
    refine Nat.le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) (by omega)
    rw [h2, mul_assoc]; exact Nat.mul_le_mul_left _ h3
  have h5 : r - 1 < r.choose 2 := by
    have := two_mul_choose_two r
    have : 3 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right _ hr
    omega
  have h6 : 0 < (t + r * (s - 1)).choose (s - 1) := Nat.choose_pos (by omega)
  calc gain r t n d s ≤ wt n d (t + r * s) s * ((t + r * (s - 1)).choose (s - 1) * (r - 1)) := Nat.mul_le_mul_left _ h4
    _ < wt n d (t + r * s) s * ((t + r * (s - 1)).choose (s - 1) * r.choose 2) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h5 h6) hf
    _ ≤ wt n d (t + r * s) (s + 1) * ((t + r * (s - 1)).choose (s - 1) * r.choose 2) := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

theorem Par.feas_down (h : Par r t n d) (hm : t + r * (s + 1) ≤ n) (hf : 0 < wt n d (t + r * (s + 1)) (s + 1)) :
    0 < wt n d (t + r * s) s := by
  obtain ⟨f1, f2⟩ := wt_pos_iff.mp hf
  refine wt_pos_iff.mpr ⟨by omega, ?_⟩
  have : r * (s + 1) = r * s + r := by ring
  have := h.hr
  omega

/-- if index `s+1` is not worse than index `s`, then `s` is better than `s-1` -/
theorem Par.down (h : Par r t n d) (hs : 1 ≤ s) (hm : t + r * (s + 1) ≤ n) (hf : 0 < wt n d (t + r * (s + 1)) (s + 1))
    (hl : lossAt r t n d (s + 1) ≤ gain r t n d (s + 1)) : lossAt r t n d s < gain r t n d s := by
  have hf' := h.feas_down hm hf
  by_cases ht : t < r
  · exact absurd hl (not_le.mpr (h.small_t ht (by omega) hm hf))
  have h1 := h.gam_lt (not_lt.mp ht) hm hs hf
  have g1 := h.gain_pos hs hf'; have g2 := h.gain_pos (by omega) hf
  have e1 := h.loss_gam hs hf'; have e2 := h.loss_gam (by omega) hf
  have a1 : (0 : ℚ) < gain r t n d s := by exact_mod_cast g1
  have a2 : (0 : ℚ) < gain r t n d (s + 1) := by exact_mod_cast g2
  have a3 : ((lossAt r t n d (s + 1) : ℕ) : ℚ) ≤ gain r t n d (s + 1) := by exact_mod_cast hl
  rw [e2] at a3
  have a4 : gam r t n d (s + 1) ≤ 1 := by
    by_contra h'
    have := mul_lt_mul_of_pos_left (not_le.mp h') a2
    rw [mul_one] at this; exact absurd a3 (not_le.mpr this)
  have a5 : ((lossAt r t n d s : ℕ) : ℚ) < gain r t n d s := by
    rw [e1]
    have := mul_lt_mul_of_pos_left (h1.trans_le a4) a1
    rwa [mul_one] at this
  exact_mod_cast a5

/-- below an index that is not worse than the one before it, the sizes increase strictly -/
theorem Par.increasing (h : Par r t n d) : ∀ s, 1 ≤ s → t + r * s ≤ n → 0 < wt n d (t + r * s) s →
    lossAt r t n d s ≤ gain r t n d s → ∀ j, j + 1 < s → bs r t n d j < bs r t n d (s - 1) := by
  intro s
  induction s with
  | zero => intro h1; omega
  | succ s ih =>
    intro _ hm hf hl j hj
    have hs : 1 ≤ s := by omega
    have hm' : t + r * s ≤ n := by have : r * (s + 1) = r * s + r := by ring
                                   omega
    have h1 := h.down hs hm hf hl
    have h2 := h.step hs hm'
    rw [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge (j + 1) s with h3 | h3
    · have := ih hs hm' (h.feas_down hm hf) h1.le j h3; omega
    · rw [show j = s - 1 by omega]; omega

theorem Par.bs_zero (h : Par r t n d) : 0 < bs r t n d 0 := by
  have := h.hkt
  have h1 : 0 < wt n d (t + r * 0) 0 := wt_pos_iff.mpr ⟨by omega, by omega⟩
  simpa [bs, ms] using h1

theorem Par.bmax_pos (h : Par r t n d) (hm : t ≤ m) : 0 < bmax r t n d m :=
  h.bs_zero.trans_le (bs_le (by have := h.hr; omega) (by simpa using hm))

theorem Par.feas_of_pos (h : Par r t n d) (hm : t + r * i ≤ n) (hb : 0 < bs r t n d i) : 0 < wt n d (t + r * i) i := by
  have h1 := h.arith hm
  rw [bs, ms] at hb
  obtain ⟨j, hj, h2⟩ := exists_ne_zero_of_sum_ne_zero hb.ne'
  have h3 := wt_pos_iff.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul h2))
  have := mem_range.mp hj
  exact wt_pos_iff.mpr ⟨by omega, by omega⟩

/-- **Lemma 2.1**, the form used in the induction -/
theorem Par.bmax_step (h : Par r t n d) (hs : 1 ≤ s) (hm : t + r * s ≤ n) (hf : 0 < wt n d (t + r * s) s) :
    bmax r t n d (t + r * (s - 1)) + (gain r t n d s - lossAt r t n d s) ≤ bmax r t n d (t + r * s) := by
  have hr := h.hr
  have hle : r * (s - 1) ≤ r * s := Nat.mul_le_mul_left _ (by omega)
  rcases le_total (gain r t n d s) (lossAt r t n d s) with h1 | h1
  · rw [Nat.sub_eq_zero_of_le h1, add_zero]; exact bmax_mono (by omega) (by omega)
  have h2 : bmax r t n d (t + r * (s - 1)) ≤ bs r t n d (s - 1) := by
    refine Finset.sup_le fun j hj => ?_
    have h3 : r * j ≤ r * (s - 1) := by have := (mem_idx (by omega)).mp hj; omega
    have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
    rcases h4.eq_or_lt with h5 | h5
    · rw [h5]
    · exact (h.increasing s hs hm hf h1 j (by omega)).le
  have h3 := h.step hs hm
  have h4 := bs_le (r := r) (t := t) (n := n) (d := d) (i := s) (by omega) le_rfl
  omega

/-- **Lemma 2.1**, last sentence, for the models inside `[m]` -/
theorem Par.consecutive (h : Par r t n d) (hmn : m ≤ n) (hj : t + r * j ≤ m) (hij : i < j)
    (hi' : bs r t n d i = bmax r t n d m) (hj' : bs r t n d j = bmax r t n d m) : j = i + 1 := by
  have hr := h.hr
  by_contra hne
  have hle : r * (j - 1) ≤ r * j := Nat.mul_le_mul_left _ (by omega)
  have pos : 0 < bs r t n d j := by rw [hj']; exact h.bmax_pos (by omega)
  have hf := h.feas_of_pos (hj.trans hmn) pos
  have h1 := h.step (s := j) (by omega) (hj.trans hmn)
  have h2 := bs_le (r := r) (t := t) (n := n) (d := d) (i := j - 1) (m := m) (by omega) (by omega)
  have h3 := h.increasing j (by omega) (hj.trans hmn) hf (by omega) i (by omega)
  omega

/-- **(2.4)**, first part: an optimal model has `k > t + (r - 1) i` -/
theorem Par.strict (h : Par r t n d) (hmn : m ≤ n) (hi : t + r * i ≤ m) (hb : bs r t n d i = bmax r t n d m) :
    d + (t + r * i) + 1 ≤ n + i := by
  have hr := h.hr
  have hin := hi.trans hmn
  have hf := h.feas_of_pos hin (by rw [hb]; exact h.bmax_pos (by omega))
  obtain ⟨f1, f2⟩ := wt_pos_iff.mp hf
  have hid := h.arith hin
  by_contra hn
  have i1 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this; have := h.hkt; omega
  have e0 : n - (t + r * i) = d - i := by omega
  have w1 : wt n d (t + r * i) i = 1 := by rw [wt, ite_eq_left f1, e0, Nat.choose_self]
  have w2 : wt n d (t + r * i) (i + 1) = d - i := by
    rw [wt, ite_eq_left (by omega), e0, show d - (i + 1) = d - i - 1 by omega,
      Nat.choose_symm (show 1 ≤ d - i by omega), Nat.choose_one_right]
  have h1 := h.step i1 hin
  have hle : r * (i - 1) ≤ r * i := Nat.mul_le_mul_left _ (by omega)
  have h2 := bs_le (r := r) (t := t) (n := n) (d := d) (i := i - 1) (m := m) (by omega) (by omega)
  have h3 := loss_ge (r := r) (t := t) (n := n) (d := d) (s := i) hr i1
  rw [w2] at h3
  have hp := h.le_p i1
  have h4 := row i1 (t + r * (i - 1))
  have h5 : t + r * (i - 1) - (i - 1) ≤ (r - 1) * (d - 1) := by
    have := h.hnd
    obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ s', i = s' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ s', d = s' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    have e1 : (b + 1) * (i + 1) = (b + 1) * i + b + 1 := by ring
    have e2 : (b + 1) * (d + 1) = b * d + b + d + 1 := by ring
    omega
  have h6 : d - 1 ≤ i * (d - i) := by
    obtain ⟨x, rfl⟩ : ∃ x, d = i + 1 + x := ⟨d - i - 1, by omega⟩
    rw [show i + 1 + x - 1 = i + x by omega, show i + 1 + x - i = 1 + x by omega]
    nlinarith [Nat.mul_le_mul_right x i1]
  have h7 : (t + r * (i - 1)).choose i ≤ (t + r * (i - 1)).choose (i - 1) * ((r - 1) * (d - i)) := by
    refine Nat.le_of_mul_le_mul_right (?_ : _ * i ≤ _ * i) (by omega)
    rw [h4, mul_assoc]
    refine Nat.mul_le_mul_left _ (h5.trans ?_)
    calc (r - 1) * (d - 1) ≤ (r - 1) * (i * (d - i)) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  have h8 : r - 1 < r.choose 2 := by
    have := two_mul_choose_two r
    have : 3 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right _ hr
    omega
  have h9 : 0 < (t + r * (i - 1)).choose (i - 1) := Nat.choose_pos (by omega)
  have h10 : gain r t n d i < lossAt r t n d i := by
    rw [gain, w1, one_mul]
    refine (h7.trans_lt ?_).trans_le h3
    calc _ < (t + r * (i - 1)).choose (i - 1) * (r.choose 2 * (d - i)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h8 (by omega)) h9
      _ = _ := by ring
  omega

/-- **(2.4)**, second part -/
theorem Par.second (h : Par r t n d) (hi : t + r * i ≤ n) : n - (t + r * i) ≤ (r - 1) * (d - i) := by
  have h1 := h.hnd; have h2 := h.arith hi; have hr := h.hr
  obtain ⟨x, rfl⟩ : ∃ x, d = i + x := ⟨d - i, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 3 := ⟨r - 3, by omega⟩
  have h3 := h.h2
  rw [show i + x - i = x by omega, show b + 3 - 1 = b + 2 by omega]
  have e1 : (b + 3) * i = b * i + 3 * i := by ring
  have e2 : (b + 2) * x = b * x + 2 * x := by ring
  have : b ≤ b * x := Nat.le_mul_of_pos_right _ (by omega)
  omega
end Ma
