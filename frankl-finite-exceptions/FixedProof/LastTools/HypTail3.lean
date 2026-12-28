module

public import FixedProof.LastTools.HypTail2

@[expose] public section

/-!
# The hypergeometric tail between two normal tails
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

lemma sum_cells (F : ℕ → ℝ) {m N : ℕ} (hm : m ≤ N) :
    ∑ n ∈ Icc m N, (F (n + 1) - F n) = F (N + 1) - F m := by
  have : Icc m N = Ico m (N + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [this, sum_Ico_sub F (by omega)]

lemma sum_cells0 (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (F (n + 1) - F n) = F (N + 1) - F 0 := sum_range_sub F _

/-- Arithmetic of the upper bound. -/
lemma upper_arith {S T0 P0 Pm PN τ δ T : ℝ} (hS : S * (PN - P0) ≤ T0 * (PN - Pm)) (hP0 : P0 ≤ 1 / 2)
    (hPm : P0 ≤ Pm) (hPN : Pm ≤ PN) (hP : P0 < PN) (hPN1 : PN ≤ 1) (hT0 : T0 ≤ 1 / 2 + δ) (hT00 : 0 ≤ T0)
    (hτ : τ ≤ δ * (1 - Pm)) (hT : T ≤ S + τ) (hδ : 0 ≤ δ) : T ≤ (1 + 3 * δ) * (1 - Pm) := by
  have h1 : (PN - Pm) * (1 - P0) ≤ (1 - Pm) * (PN - P0) := by nlinarith
  have h2 : S * (PN - P0) * (1 - P0) ≤ T0 * (1 - Pm) * (PN - P0) := by
    calc _ ≤ T0 * (PN - Pm) * (1 - P0) := mul_le_mul_of_nonneg_right hS (by linarith)
      _ = T0 * ((PN - Pm) * (1 - P0)) := by ring
      _ ≤ T0 * ((1 - Pm) * (PN - P0)) := mul_le_mul_of_nonneg_left h1 hT00
      _ = _ := by ring
  have h3 : S * (1 - P0) ≤ T0 * (1 - Pm) := by
    refine le_of_mul_le_mul_right (a := PN - P0) ?_ (by linarith); linarith
  have h4 : T0 * (1 - Pm) ≤ (1 / 2 + δ) * (1 - Pm) := mul_le_mul_of_nonneg_right hT0 (by linarith)
  have h5 : S ≤ 2 * ((1 / 2 + δ) * (1 - Pm)) := by
    rcases le_total S 0 with h | h
    · have : 0 ≤ (1 / 2 + δ) * (1 - Pm) := mul_nonneg (by linarith) (by linarith)
      linarith
    · nlinarith
  linarith

/-- Arithmetic of the lower bound. -/
lemma lower_arith {S S0 T0 P0 Pm PN τ δ T : ℝ} (hS : (PN - Pm) * S0 ≤ (PN - P0) * S)
    (hP0 : 1 / 2 ≤ P0) (hPm : Pm ≤ 1) (hPN : Pm ≤ PN) (hPN1 : PN ≤ 1) (hS00 : 0 ≤ S)
    (hT0 : 1 / 2 - δ ≤ T0) (hS0 : T0 - τ ≤ S0) (hτ0 : τ ≤ δ) (hδ : δ ≤ 1 / 10) (_hδ0 : 0 ≤ δ)
    (hfar : 1 - PN ≤ δ * (1 - Pm)) (hT : S ≤ T) : (1 - 5 * δ) * (1 - Pm) ≤ T := by
  have h1 : (PN - P0) * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right (by linarith) hS00
  have h2 : (PN - Pm) * (1 / 2 - 2 * δ) ≤ (PN - Pm) * S0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (1 - δ) * (1 - Pm) ≤ PN - Pm := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 / 2 - 2 * δ)
  have h5 : 0 ≤ 1 - Pm := by linarith
  have h6 : (1 - 5 * δ) * (1 - Pm) ≤ 2 * ((1 - δ) * (1 - Pm) * (1 / 2 - 2 * δ)) := by
    have : 0 ≤ δ ^ 2 * (1 - Pm) := by positivity
    nlinarith
  linarith

namespace Bulk

variable {μ : ℝ} {l s k : ℕ} (h : Bulk μ l s k) (hL : Large μ √l)
include h hL

/-- The relative error at the centre. -/
noncomputable def _root_.LastTools.del (μ : ℝ) (l : ℕ) : ℝ := 10 / (μ * √l)

lemma del_pos : 0 < del μ l := by have := h.pos; have := h.q_pos; unfold del; positivity

lemma del_le : 200 * del μ l ≤ 1 := by
  have h1 := hL.l3
  have hμ := h.pos
  have hq := h.q_pos
  rw [div_le_iff₀ hμ] at h1
  unfold del
  rw [← mul_div_assoc, div_le_one (by positivity)]; linarith

lemma bet_le : 40 * bet μ l ≤ 1 := by
  have hq := h.q_pos
  unfold bet
  rw [← mul_div_assoc, div_le_one hq]; exact hL.l1

lemma ten_bet : 10 * bet μ l ≤ μ * (μ ^ 2 / 64) * √l / 65536 := by
  unfold bet; exact hL.l5

/-- In the window the two exponentially small terms are negligible. -/
lemma negligible {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ μ * (μ ^ 2 / 64) * √l / 4) {z : ℝ}
    (hz : (μ * (μ ^ 2 / 64) * √l) ^ 2 / 8 ≤ z) : 2 * Real.exp (-z) ≤ del μ l * Psi t := by
  set R := μ * (μ ^ 2 / 64) * √l with hR
  have h1 := le_Psi ht0
  have h2 := hL.l4
  have h3 : t ^ 2 ≤ R ^ 2 / 16 := by
    have := pow_le_pow_left₀ ht0 ht 2; linarith
  have h4 : Real.exp (-z) ≤ Real.exp (-(R ^ 2 / 16)) * Real.exp (-t ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h5 := Real.exp_pos (-t ^ 2)
  have h6 : del μ l = 10 * (1 / (μ * √l)) := by unfold del; ring
  have h7 := h.del_pos hL
  calc 2 * Real.exp (-z) ≤ (2 * Real.exp (-(R ^ 2 / 16))) * Real.exp (-t ^ 2) := by linarith
    _ ≤ 1 / (μ * √l) * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_right h2 h5.le
    _ = del μ l * (0.1 * Real.exp (-t ^ 2)) := by rw [h6]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h7.le

/-- Reference data for a position in the inner window. -/
lemma inner {a : ℕ} (ha : 0 ≤ ypos l s k a) (ha1 : ypos l s k a ≤ μ * (μ ^ 2 / 64) * √l / 16) :
    ∃ a₀ N m : ℕ, a = a₀ + m ∧ m ≤ N ∧ a₀ = ⌈(s : ℝ) * (k / l)⌉₊ ∧ 0 ≤ ypos l s k a₀ ∧
      ypos l s k a₀ ≤ 1 / √(bvar l s k) ∧
      (∀ n ≤ N, 0 ≤ ypos l s k (a₀ + n) ∧
        ypos l s k (a₀ + n) + 1 / √(bvar l s k) ≤ μ ^ 2 / 64 * √l ∧ a₀ + n ≤ s ∧
        0 < hyp l k s (a₀ + n)) ∧
      μ ^ 2 / 64 * √l / 2 ≤ ypos l s k (a₀ + N + 1) ∧
      hT l k s (a₀ + N + 1) ≤ 2 * Real.exp (-((μ * (μ ^ 2 / 64) * √l) ^ 2 / 8)) := by
  obtain ⟨N, y0, y1, hN, hfar⟩ := h.window hL
  set a₀ := ⌈(s : ℝ) * (k / l)⌉₊ with ha₀
  have hs := h.sd_pos
  have hμ := h.pos
  have hq := h.q_pos
  have hl := h.l_pos
  have hη : 0 < 1 / √(bvar l s k) := by positivity
  have hle : a₀ ≤ a := by
    refine Nat.ceil_le.2 ?_
    have : 0 ≤ ypos l s k a * √(bvar l s k) := by positivity
    unfold ypos at this; rw [div_mul_cancel₀ _ hs.ne'] at this; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨a₀, N, m, rfl, ?_, rfl, y0, y1, fun n hn => ?_, hfar, ?_⟩
  · by_contra hc
    have hc : N + 1 ≤ m := by omega
    have h2 : ypos l s k (a₀ + N + 1) ≤ ypos l s k (a₀ + m) := by
      rw [add_assoc, h.ypos_add, h.ypos_add]
      have : ((N + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hc
      gcongr
    have h3 : μ * (μ ^ 2 / 64) * √l / 16 < μ ^ 2 / 64 * √l / 2 := by
      have : 0 < μ ^ 2 / 64 * √l := by positivity
      nlinarith [h.le_one]
    linarith
  · have h1 : 0 ≤ ypos l s k (a₀ + n) := by rw [h.ypos_add]; positivity
    have h2 := hN n hn
    have h3 : ypos l s k (a₀ + n) ≤ μ / 2 * √l := by
      have : μ ^ 2 / 64 * √l ≤ μ / 2 * √l := by
        refine mul_le_mul_of_nonneg_right ?_ hq.le
        nlinarith [h.le_one]
      linarith
    have h4 := h.hyp_pos _ h1 h3
    refine ⟨h1, h2, ?_, h4⟩
    by_contra hc
    rw [hyp_eq_zero (not_le.1 hc)] at h4; exact lt_irrefl _ h4
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · have := h.dk; rw [h0] at this; simp at this; linarith
      · exact h0
    set u := μ / 2 * √l * (μ ^ 2 / 64 * √l / 2) with hu
    have hu0 : 0 ≤ u := by positivity
    refine (hT_far h.hk hk0 h.hs hu0 ?_).trans (le_of_eq ?_)
    · have h5 := mul_le_mul h.le_sd hfar (by positivity) hs.le
      refine h5.trans (le_of_eq ?_)
      unfold ypos; field_simp
    · congr 2
      have := Real.mul_self_sqrt hl.le
      have e : u = μ * (μ ^ 2 / 64) / 4 * (√l * √l) := by rw [hu]; ring
      rw [this] at e
      rw [e, mul_pow (μ * (μ ^ 2 / 64)) (√l), Real.sq_sqrt hl.le]; field_simp; ring

/-- Upper bound for the tail. -/
theorem hT_le {a : ℕ} (ha : 0 ≤ ypos l s k a)
    (ha1 : ypos l s k a ≤ μ * (μ ^ 2 / 64) * √l / 16) :
    hT l k s a ≤ Psi (bendL (bet μ l) (ypos l s k a) - 60 * del μ l) := by
  obtain ⟨a₀, N, m, rfl, hm, ha₀, y0, y1, hN, hfar, htail⟩ := h.inner hL ha ha1
  have hη : 0 < 1 / √(bvar l s k) := by have := h.sd_pos; positivity
  have hηβ := h.step_le
  have hβ0 := h.bet_pos
  have hβ1 := h.bet_le hL
  have hδ := h.del_pos hL
  have hδ1 := h.del_le hL
  have hq := h.q_pos
  have hμ := h.pos
  set η := 1 / √(bvar l s k) with hηd
  set β := bet μ l with hβ
  set δ := del μ l with hδd
  have hβR : β * (μ ^ 2 / 64 * √l) = 1 / 16 := by rw [hβ]; unfold bet; field_simp; norm_num
  set Y : ℕ → ℝ := fun n => ypos l s k (a₀ + n) with hY
  have hYs : ∀ n, Y (n + 1) = Y n + η := fun n => h.ypos_succ (a₀ + n)
  set F : ℕ → ℝ := fun n => Phi (bendL β (Y n)) with hF
  -- monotone on the window
  have mono : ∀ n ≤ N, bendL β (Y n) < bendL β (Y (n + 1)) := by
    intro n hn
    obtain ⟨p1, p2, _, _⟩ := hN n hn
    have e : bendL β (Y (n + 1)) - bendL β (Y n) = η * (1 - β * (2 * Y n + η)) := by
      rw [hYs]; unfold bendL; ring
    have : β * (Y n + η) ≤ 1 / 16 := by
      rw [← hβR]; exact mul_le_mul_of_nonneg_left p2 hβ0.le
    have q : 0 < 1 - β * (2 * Y n + η) := by nlinarith [mul_pos hβ0 hη]
    have := mul_pos hη q
    linarith
  have key := tail_compare (W := fun n => hyp l k s (a₀ + n)) (g := fun n => F (n + 1) - F n)
    (N := N) (fun n hn => sub_pos.2 (strictMono_Phi (mono n hn))) (fun n hn => ?_) hm
  · rw [sum_cells F hm, sum_cells0] at key
    have hsp : ∀ {j : ℕ}, j ≤ N → hT l k s (a₀ + j) =
        ∑ n ∈ Icc j N, hyp l k s (a₀ + n) + hT l k s (a₀ + N + 1) := fun hj =>
      hT_split h (fun n hn => (hN n hn).2.2.1) hj
    have hS0 : ∑ n ∈ range (N + 1), hyp l k s (a₀ + n) ≤ hT l k s a₀ := by
      have := hsp (Nat.zero_le N)
      rw [add_zero] at this
      have e : Icc 0 N = range (N + 1) := by ext; simp
      rw [this, e]; linarith [hT_nonneg l k s (a₀ + N + 1)]
    have hF0 : F 0 ≤ 1 / 2 := by
      rw [← Phi_zero]
      refine strictMono_Phi.monotone ?_
      have : Y 0 ≤ β := y1.trans hηβ
      have : 0 ≤ β * Y 0 ^ 2 := by positivity
      unfold bendL; linarith
    have hFm : ∀ i j, i ≤ j → j ≤ N + 1 → F i ≤ F j := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => intro _; rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (strictMono_Phi (mono j (by omega))).le
    have hcen0 : |hT l k s a₀ - 1 / 2| ≤ δ := hT_centre h ha₀
    have hcen := abs_le.1 hcen0
    have hbm : bendL β (Y m) ≤ Y m := by
      have : 0 ≤ β * (10 + Y m ^ 2) := by positivity
      unfold bendL; linarith
    have hneg : 2 * Real.exp (-((μ * (μ ^ 2 / 64) * √l) ^ 2 / 8)) ≤ δ * (1 - F m) := by
      refine (h.negligible hL ha (ha1.trans ?_) le_rfl).trans
        (mul_le_mul_of_nonneg_left (Psi_anti hbm) hδ.le)
      have : 0 ≤ μ * (μ ^ 2 / 64) * √l := by positivity
      linarith
    have hmain := upper_arith (T := hT l k s (a₀ + m)) (T0 := hT l k s a₀) (δ := δ)
      (key.trans (mul_le_mul_of_nonneg_right hS0 (sub_nonneg.2 (hFm m (N + 1) (by omega) le_rfl))))
      hF0 (hFm 0 m (Nat.zero_le _) (by omega)) (hFm m (N + 1) (by omega) le_rfl)
      ((strictMono_Phi (mono 0 (Nat.zero_le _))).trans_le (hFm 1 (N + 1) (by omega) le_rfl))
      (Phi_lt_one _).le (by linarith [hcen.2]) (hT_nonneg _ _ _ _) hneg
      ((hsp hm).trans_le (by linarith)) hδ.le
    refine hmain.trans ?_
    have hsh := Psi_shift (t := bendL β (Y m)) (δ := 60 * δ) ?_ (by linarith) (by linarith)
    · refine le_trans (le_of_eq ?_) hsh
      change _ = (1 + 60 * δ / 20) * (1 - F m); ring
    · obtain ⟨p1, p2, _, _⟩ := hN m hm
      have : β * Y m ≤ 1 / 16 := by
        rw [← hβR]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
      have : β * Y m ^ 2 ≤ 1 / 16 * Y m := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right this p1
      have p1' : 0 ≤ Y m := p1
      unfold bendL; linarith
  · obtain ⟨p1, p2, _, _⟩ := hN n hn.le
    obtain ⟨p3, p4, _, _⟩ := hN (n + 1) hn
    have p4 : Y (n + 1) + η ≤ μ ^ 2 / 64 * √l := p4
    rw [hYs] at p4
    have c1 := cell_lower (y := Y n) (η := η) (β := β) p1 hη hηβ (by linarith) (by
      rw [← hβR]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le)
    have c2 := h.grid_le (a₀ + n) p1
    have e1 : F (n + 1 + 1) - F (n + 1) = Phi (bendL β (Y n + 2 * η)) - Phi (bendL β (Y n + η)) := by
      simp only [hF]; rw [hYs, hYs]; congr 3; ring
    have e2 : F (n + 1) - F n = Phi (bendL β (Y n + η)) - Phi (bendL β (Y n)) := by
      simp only [hF]; rw [hYs]
    have p5 : 0 ≤ F (n + 1) - F n := (sub_pos.2 (strictMono_Phi (mono n hn.le))).le
    change hyp l k s (a₀ + n + 1) * (F (n + 1) - F n) ≤ hyp l k s (a₀ + n) * _
    calc _ ≤ (Real.exp (-(Y n * η) + η * β * (1 + Y n ^ 2)) * hyp l k s (a₀ + n)) *
          (F (n + 1) - F n) := mul_le_mul_of_nonneg_right c2 p5
      _ = hyp l k s (a₀ + n) * (Real.exp (-(Y n * η) + η * β * (1 + Y n ^ 2)) *
          (F (n + 1) - F n)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (hyp_nonneg _ _ _ _)
          rw [e1, e2]; exact c1

/-- Lower bound for the tail. -/
theorem le_hT {a : ℕ} (ha : 0 ≤ ypos l s k a)
    (ha1 : ypos l s k a ≤ μ * (μ ^ 2 / 64) * √l / 16) :
    Psi (bendU (bet μ l) (ypos l s k a) + 200 * del μ l) ≤ hT l k s a := by
  obtain ⟨a₀, N, m, rfl, hm, ha₀, y0, y1, hN, hfar, htail⟩ := h.inner hL ha ha1
  have hη : 0 < 1 / √(bvar l s k) := by have := h.sd_pos; positivity
  have hβ0 := h.bet_pos
  have hβ1 := h.bet_le hL
  have hδ := h.del_pos hL
  have hδ1 := h.del_le hL
  have hq := h.q_pos
  have hμ := h.pos
  have hl2 := hL.l2
  set η := 1 / √(bvar l s k) with hηd
  have hβd : 4 / μ ^ 2 / √l = bet μ l := rfl
  rw [hβd] at hl2
  set β := bet μ l with hβ
  set δ := del μ l with hδd
  have hβR : β * (μ ^ 2 / 64 * √l) = 1 / 16 := by rw [hβ]; unfold bet; field_simp; norm_num
  set Y : ℕ → ℝ := fun n => ypos l s k (a₀ + n) with hY
  have hYs : ∀ n, Y (n + 1) = Y n + η := fun n => h.ypos_succ (a₀ + n)
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by simp only [hY]; rw [h.ypos_add]; positivity
  set F : ℕ → ℝ := fun n => Phi (bendU β (Y n)) with hF
  have mono : ∀ n, F n ≤ F (n + 1) := by
    intro n
    refine strictMono_Phi.monotone ?_
    have := hY0 n
    rw [hYs]; unfold bendU; gcongr <;> linarith
  have hFm : Monotone F := monotone_nat_of_le_succ mono
  have key := tail_compare (g := fun n => hyp l k s (a₀ + n)) (W := fun n => F (n + 1) - F n)
    (N := N) (fun n hn => (hN n hn).2.2.2) (fun n hn => ?_) hm
  · rw [sum_cells F hm, sum_cells0] at key
    have hsp : ∀ {j : ℕ}, j ≤ N → hT l k s (a₀ + j) =
        ∑ n ∈ Icc j N, hyp l k s (a₀ + n) + hT l k s (a₀ + N + 1) := fun hj =>
      hT_split h (fun n hn => (hN n hn).2.2.1) hj
    have hS0 : hT l k s a₀ - hT l k s (a₀ + N + 1) ≤ ∑ n ∈ range (N + 1), hyp l k s (a₀ + n) := by
      have := hsp (Nat.zero_le N)
      rw [add_zero] at this
      have e : Icc 0 N = range (N + 1) := by ext; simp
      rw [this, e]; linarith
    have hF0 : 1 / 2 ≤ F 0 := by
      rw [← Phi_zero]
      refine strictMono_Phi.monotone ?_
      have := hY0 0
      unfold bendU; positivity
    have hcen0 : |hT l k s a₀ - 1 / 2| ≤ δ := hT_centre h ha₀
    have hcen := abs_le.1 hcen0
    set R := μ * (μ ^ 2 / 64) * √l with hR
    have hR0 : 0 ≤ R := by positivity
    have hYm : Y m ≤ R / 16 := ha1
    have hbm0 : 0 ≤ bendU β (Y m) := by have := hY0 m; unfold bendU; positivity
    have hbm : bendU β (Y m) ≤ R / 4 := by
      obtain ⟨p1, p2, _, _⟩ := hN m hm
      have q1 : β * Y m ≤ 1 / 16 := by
        rw [← hβR]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
      have q2 : β * Y m ^ 2 ≤ 1 / 16 * Y m := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right q1 p1
      have q3 : 10 * β ≤ R / 65536 := h.ten_bet hL
      unfold bendU; linarith
    have hn1 := h.negligible hL hbm0 hbm (z := R ^ 2 / 8) le_rfl
    have hfar2 : 1 - F (N + 1) ≤ δ * (1 - F m) := by
      have r1 : Psi (bendU β (Y (N + 1))) ≤ Real.exp (-(Y (N + 1) ^ 2 / 2)) := by
        refine (Psi_anti ?_).trans (Psi_le_exp (hY0 _))
        have := hY0 (N + 1)
        have : 0 ≤ β * (10 + Y (N + 1) ^ 2) := by positivity
        unfold bendU; linarith
      have r2 : R ^ 2 / 8 ≤ Y (N + 1) ^ 2 / 2 := by
        have : R / 2 ≤ Y (N + 1) := by
          refine le_trans ?_ hfar
          have : R ≤ μ ^ 2 / 64 * √l := by
            rw [hR, mul_assoc]; exact mul_le_of_le_one_left (by positivity) h.le_one
          linarith
        nlinarith
      have r3 := h.negligible hL hbm0 hbm r2
      have r4 := Real.exp_pos (-(Y (N + 1) ^ 2 / 2))
      change Psi (bendU β (Y (N + 1))) ≤ δ * Psi (bendU β (Y m))
      linarith
    have hτ : hT l k s (a₀ + N + 1) ≤ δ := by
      refine htail.trans (hn1.trans ?_)
      exact mul_le_of_le_one_right hδ.le (Psi_lt_one _).le
    have hmain := lower_arith (T := hT l k s (a₀ + m)) (T0 := hT l k s a₀) (δ := δ)
      key hF0 (Phi_lt_one _).le (hFm (by omega)) (Phi_lt_one _).le
      (sum_nonneg fun _ _ => hyp_nonneg _ _ _ _) (by linarith [hcen.1]) hS0 hτ (by linarith) hδ.le
      hfar2 (by rw [hsp hm]; linarith [hT_nonneg l k s (a₀ + N + 1)])
    refine le_trans ?_ hmain
    have hsh := Psi_shift (t := bendU β (Y m) + 200 * δ) (δ := 200 * δ) (by linarith) (by linarith)
      (by linarith)
    rw [add_sub_cancel_right] at hsh
    have hP := Psi_pos (bendU β (Y m) + 200 * δ)
    have hsh' := mul_le_mul_of_nonneg_left hsh (by linarith : 0 ≤ 1 - 5 * δ)
    change _ ≤ (1 - 5 * δ) * Psi (bendU β (Y m))
    refine le_trans ?_ hsh'
    rw [← mul_assoc]
    refine le_mul_of_one_le_left hP.le ?_
    nlinarith
  · obtain ⟨p1, p2, _, _⟩ := hN n hn.le
    have c1 := cell_upper (y := Y n) (η := η) (β := β) p1 hη.le hβ0.le
    have c2 := h.le_grid (a₀ + n) p1 (by
      have : μ ^ 2 / 64 * √l ≤ μ / 2 * √l := by
        refine mul_le_mul_of_nonneg_right ?_ hq.le
        nlinarith [h.le_one]
      linarith)
    have e1 : F (n + 1 + 1) - F (n + 1) = Phi (bendU β (Y n + 2 * η)) - Phi (bendU β (Y n + η)) := by
      simp only [hF]; rw [hYs, hYs]; congr 3; ring
    have e2 : F (n + 1) - F n = Phi (bendU β (Y n + η)) - Phi (bendU β (Y n)) := by
      simp only [hF]; rw [hYs]
    have p5 : 0 ≤ F (n + 1) - F n := sub_nonneg.2 (mono n)
    change (F (n + 1 + 1) - F (n + 1)) * hyp l k s (a₀ + n) ≤ (F (n + 1) - F n) *
      hyp l k s (a₀ + n + 1)
    calc _ ≤ (Real.exp (-(Y n * η) - η * β * (1 + Y n ^ 2)) * (F (n + 1) - F n)) *
          hyp l k s (a₀ + n) := by
            refine mul_le_mul_of_nonneg_right ?_ (hyp_nonneg _ _ _ _)
            rw [e1, e2]; exact c1
      _ = (F (n + 1) - F n) * (Real.exp (-(Y n * η) - η * β * (1 + Y n ^ 2)) *
          hyp l k s (a₀ + n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c2 p5

end Bulk

end LastTools
