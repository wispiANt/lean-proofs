module

public import FixedProof.Ma.Coef

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 5.1. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

namespace Stage
variable {e : Fin n} {D : Family n}

/-- strict inequality for one `z`, or all `θ` and all `λ` vanish -/
theorem strictify {ι κ : Type*} (Z : Finset ι) (A B : ι → Finset κ) (θ l : ι → κ → ℝ) (K : ι → ℝ)
    (hθ : ∀ z ∈ Z, ∀ F ∈ A z, 0 ≤ θ z F) (hl : ∀ z ∈ Z, ∀ F ∈ B z, 0 ≤ l z F) (hK : ∀ z ∈ Z, 0 ≤ K z)
    (h : ∀ z ∈ Z, ∑ F ∈ A z, θ z F ≤ K z + ∑ W ∈ B z, l z W)
    (h2 : ∀ z ∈ Z, ∀ F₀ ∈ A z, ∑ F ∈ A z, θ z F + θ z F₀ ≤ K z + ∑ W ∈ B z, l z W) :
    ∑ z ∈ Z, (∑ F ∈ A z, θ z F - ∑ W ∈ B z, l z W) ≤ ∑ z ∈ Z, K z ∧
    (∑ z ∈ Z, (∑ F ∈ A z, θ z F - ∑ W ∈ B z, l z W) = ∑ z ∈ Z, K z →
      (∀ z ∈ Z, ∀ F ∈ A z, θ z F = 0) ∧ ∀ z ∈ Z, ∀ F ∈ B z, l z F = 0) := by
  have le : ∀ z ∈ Z, ∑ F ∈ A z, θ z F - ∑ W ∈ B z, l z W ≤ K z := fun z hz => by linarith [h z hz]
  refine ⟨sum_le_sum le, fun heq => ?_⟩
  have a1 : ∀ z ∈ Z, ∀ F ∈ A z, θ z F = 0 := fun z hz F hF => by
    by_contra hne
    have h3 : 0 < θ z F := lt_of_le_of_ne (hθ z hz F hF) (Ne.symm hne)
    exact (sum_lt_sum le ⟨z, hz, by linarith [h2 z hz F hF]⟩).ne heq
  refine ⟨a1, fun z hz F hF => ?_⟩
  by_contra hne
  have h3 : 0 < l z F := lt_of_le_of_ne (hl z hz F hF) (Ne.symm hne)
  have h4 : ∀ z ∈ Z, ∑ F ∈ A z, θ z F - ∑ W ∈ B z, l z W ≤ 0 := fun z hz => by
    rw [sum_eq_zero (a1 z hz)]; linarith [sum_nonneg (hl z hz)]
  have h5 : ∑ z ∈ Z, (∑ F ∈ A z, θ z F - ∑ W ∈ B z, l z W) < ∑ z ∈ Z, 0 := by
    refine sum_lt_sum h4 ⟨z, hz, ?_⟩
    rw [sum_eq_zero (a1 z hz)]; linarith [single_le_sum (hl z hz) hF]
  rw [sum_const_zero] at h5
  linarith [sum_nonneg hK]

theorem extra_sum (A : Family n) (θ : PointSet n → ℝ) {F₀ : PointSet n} (hF : F₀ ∈ A) :
    ∑ F ∈ A, (if F = F₀ then (2 : ℝ) else 1) * θ F = ∑ F ∈ A, θ F + θ F₀ := by
  have e1 : ∀ F ∈ A, (if F = F₀ then (2 : ℝ) else 1) * θ F = θ F + if F = F₀ then θ F else 0 := fun F _ => by
    split_ifs <;> ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_ite_eq', ite_eq_left hF]

theorem plain_le (A : Family n) (θ : PointSet n → ℝ) (h : ∀ F ∈ A, 0 ≤ θ F) (F₀ : PointSet n) :
    ∑ F ∈ A, θ F ≤ ∑ F ∈ A, (if F = F₀ then (2 : ℝ) else 1) * θ F :=
  sum_le_sum fun F hF => by have := h F hF; split_ifs <;> linarith

theorem Rz_sum (S : Stage r t m p s e D) : ∑ z ∈ Tp p e, ((Rz p e D z).card : ℝ) ≤ (r - 1) * (Rs p e D).card := by
  have h1 : ∑ z ∈ Tp p e, (Rz p e D z).card ≤ (r - 1) * (Rs p e D).card := by
    rw [← S.card_Tp, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun z _ => card_le_card (filter_subset _ _)
  have h2 : ((∑ z ∈ Tp p e, (Rz p e D z).card : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (Rs p e D).card := by exact_mod_cast h1
  rw [Nat.cast_sub (by have := S.G.hr; omega)] at h2
  push_cast at h2; exact h2

/-- the conclusion of Lemma 5.1 about equality, (5.2) -/
def NoFail (p : ℕ) (e : Fin n) (D : Family n) : Prop :=
  (∀ z ∈ Tp p e, ∀ F ∈ Gs p e D, tr p e F = 0 → el p e D z F = 0) ∧
  ∀ z ∈ Tp p e, ∀ W ∈ Gs p e D, z ∈ W → tr p e W = 1 → mu p e D z W = 0

theorem tr0_out {F : PointSet n} (h : tr p e F = 0) {z : Fin n} (hz : z ∈ Tp p e) : z ∉ F := fun h' => by
  have := tr_pos hz h'; omega

/-- **(5.7)** with its equality case. Here `N₀ = |G_0|`. -/
theorem case_one (S : Stage r t m p s e D) :
    ((r : ℝ) - 1) * ((Gs p e D).filter fun F => tr p e F = 0).card ≤ (r - 1) * (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (if tr p e F = 1 then ((p : ℝ) - s + 1) / s else tr p e F) ∧
    (((r : ℝ) - 1) * ((Gs p e D).filter fun F => tr p e F = 0).card = (r - 1) * (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (if tr p e F = 1 then ((p : ℝ) - s + 1) / s else tr p e F) → NoFail p e D) := by
  have hr := S.G.hr
  have sR : (0 : ℝ) < s := by exact_mod_cast S.hs
  set f : ℕ → ℝ := fun j => if j = 0 then 1 / (s : ℝ) else 0 with hf
  have key := strictify (Tp p e) (Gout p e D) (Gin p e D) (fun z F => f (tr p e F) * el p e D z F)
    (fun z W => f (tr p e W - 1) * mu p e D z W) (fun z => (Rz p e D z).card + ∑ W ∈ Gin p e D z, if tr p e W = 1 then (0 : ℝ) else 1)
    (fun z _ F _ => mul_nonneg (by simp only [hf]; split_ifs <;> positivity) (Nat.cast_nonneg _))
    (fun z _ F _ => mul_nonneg (by simp only [hf]; split_ifs <;> positivity) (Nat.cast_nonneg _))
    (fun z _ => add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun W _ => by split_ifs <;> norm_num))
  have conv : ∀ z ∈ Tp p e, ∀ F₀, ∑ F ∈ Gout p e D z, (if F = F₀ then (2 : ℝ) else 1) * (f (tr p e F) * el p e D z F) ≤
      (Rz p e D z).card + ∑ W ∈ Gin p e D z, (if tr p e W = 1 then (0 : ℝ) else 1) + ∑ W ∈ Gin p e D z, f (tr p e W - 1) * mu p e D z W := by
    intro z hz F₀
    have h1 := S.five_six hz F₀
    rw [sum_filter] at h1
    rw [add_assoc, ← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · refine sum_congr rfl fun F _ => ?_
      by_cases h : tr p e F = 0
      · simp only [hf, ite_eq_left h]; rw [div_mul_eq_mul_div, one_mul]
      · simp only [hf, ite_eq_right h]; simp
    · congr 1
      refine sum_congr rfl fun W hW => ?_
      have h2 := tr_pos hz (mem_Gin.mp hW).2
      by_cases h : tr p e W = 1
      · simp only [hf, h, ite_true, Nat.sub_self]; rw [zero_add, div_mul_eq_mul_div, one_mul]
      · simp only [hf, ite_eq_right h, ite_eq_right (show ¬ tr p e W - 1 = 0 by omega)]; simp
  have hθ0 : ∀ z, ∀ F ∈ Gout p e D z, 0 ≤ f (tr p e F) * (el p e D z F : ℝ) := fun z F _ =>
    mul_nonneg (by simp only [hf]; split_ifs <;> positivity) (Nat.cast_nonneg _)
  obtain ⟨k1, k2⟩ := key (fun z hz => (plain_le _ _ (hθ0 z) ∅).trans (conv z hz ∅))
    (fun z hz F₀ hF₀ => by rw [← extra_sum _ (fun F => f (tr p e F) * (el p e D z F : ℝ)) hF₀]; exact conv z hz F₀)
  rw [← S.total f] at k1 k2
  rw [sum_add_distrib, sum_in fun W => if tr p e W = 1 then (0 : ℝ) else 1] at k1 k2
  have hR := S.Rz_sum
  -- evaluation of the left side
  have ev : ∑ F ∈ Gs p e D, (((r - 1 : ℕ) - (tr p e F : ℝ)) * (f (tr p e F) * (s - tr p e F)) -
      tr p e F * (f (tr p e F - 1) * (p - s + tr p e F))) - ∑ F ∈ Gs p e D, (tr p e F : ℝ) * (if tr p e F = 1 then (0 : ℝ) else 1) =
      ((r : ℝ) - 1) * ((Gs p e D).filter fun F => tr p e F = 0).card -
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (if tr p e F = 1 then ((p : ℝ) - s + 1) / s else tr p e F) := by
    rw [← sum_sub_distrib, sum_filter, card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun F _ => ?_
    rcases Nat.lt_or_ge (tr p e F) 1 with h | h
    · have h : tr p e F = 0 := by omega
      simp only [hf, h, Nat.cast_sub (show 1 ≤ r by omega)]
      simp; rw [inv_mul_cancel₀ sR.ne', mul_one]
    rcases h.eq_or_lt with h | h
    · simp only [hf, ← h]; simp; ring
    · have h1 : tr p e F ≠ 0 := by omega
      have h2 : tr p e F ≠ 1 := by omega
      have h3 : tr p e F - 1 ≠ 0 := by omega
      have h4 : 1 ≤ tr p e F := by omega
      simp only [hf, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; simp
  refine ⟨by linarith, fun heq => ?_⟩
  obtain ⟨a1, a2⟩ := k2 (le_antisymm k1 (by linarith))
  refine ⟨fun z hz F hF h => ?_, fun z hz W hW hzW h => ?_⟩
  · have h1 := a1 z hz F (mem_Gout.mpr ⟨hF, tr0_out h hz⟩)
    simp only [hf, h, ite_true] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · exact_mod_cast h2
  · have h1 := a2 z hz W (mem_Gin.mpr ⟨hW, hzW⟩)
    simp only [hf, h, Nat.sub_self, ite_true] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · exact_mod_cast h2

/-- Ma's `γ` -/
noncomputable def gamma (r s p : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Icc 1 (r - 1), c j * (if j ≤ s then (p.choose (s - j) : ℝ) else 0)) / p.choose s

theorem pR (S : Stage r t m p s e D) : (p : ℝ) = t + r * (s - 1) := by
  have := congrArg (Nat.cast : ℕ → ℝ) S.p_eq
  push_cast [Nat.cast_sub S.hs] at this; exact this

/-- Case 2 of Lemma 5.1 -/
theorem case_two (S : Stage r t m p s e D) {c : ℕ → ℝ} (h : Case2 r t s c ((p : ℝ) - s + 1)) :
    min 1 (gamma r s p c) * ((Gs p e D).filter fun F => tr p e F = 0).card ≤ (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), c (tr p e F) / (r - 1).choose (tr p e F) ∧
    (min 1 (gamma r s p c) * ((Gs p e D).filter fun F => tr p e F = 0).card = (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), c (tr p e F) / (r - 1).choose (tr p e F) → NoFail p e D) := by
  have hr := S.G.hr
  have hα := h.alp
  have bR : (0 : ℝ) < r - 1 := by have : (3 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have sR : (0 : ℝ) < s := by exact_mod_cast S.hs
  set Δ : ℝ := (p : ℝ) - s + 1 with hΔ
  set α := Case2.al c Δ s r with hα'
  have p0 : ∀ z ∈ Tp p e, ∀ F ∈ Gout p e D z, 0 < α (tr p e F) := fun z hz F hF => hα.pos _ (S.tr_lt hz (mem_Gout.mp hF).2)
  have p1 : ∀ z, ∀ F ∈ Gin p e D z, 0 < α (tr p e F - 1) := fun z F _ => hα.pos _ (by have := S.tr_le F; omega)
  obtain ⟨k1, k2⟩ := strictify (Tp p e) (Gout p e D) (Gin p e D) (fun z F => α (tr p e F) * el p e D z F)
    (fun z W => α (tr p e W - 1) * mu p e D z W) (fun z => (Rz p e D z).card)
    (fun z hz F hF => mul_nonneg (p0 z hz F hF).le (Nat.cast_nonneg _))
    (fun z _ F hF => mul_nonneg (p1 z F hF).le (Nat.cast_nonneg _)) (fun z _ => Nat.cast_nonneg _)
    (fun z hz => (plain_le _ _ (fun F hF => mul_nonneg (p0 z hz F hF).le (Nat.cast_nonneg _)) ∅).trans (S.five_eleven hα hz ∅))
    (fun z hz F₀ hF₀ => by
      rw [← extra_sum _ (fun F => α (tr p e F) * (el p e D z F : ℝ)) hF₀]; exact S.five_eleven hα hz F₀)
  rw [← S.total α] at k1 k2
  have hR := S.Rz_sum
  have hγ : gamma r s p c = Q c Δ s (r - 1) 0 * s := by
    have h1 := Q_tail c (D := Δ) (b := r - 1) S.s_le hΔ (r - 1) le_rfl (by omega)
    simp only [Nat.sub_self, zero_add, Nat.sub_zero] at h1
    have h2 : (0 : ℝ) < p.choose s := by exact_mod_cast Nat.choose_pos S.s_le
    rw [gamma, h1, mul_div_assoc, div_self h2.ne', mul_one]
  have hγ2 : Case2.Qt c Δ s (r - 1) 0 * s = min 1 (gamma r s p c) := by
    rw [Case2.Qt, ite_eq_left rfl, hγ, min_mul_of_nonneg _ _ sR.le, one_div, inv_mul_cancel₀ sR.ne', min_comm]
  -- one term
  have term : ∀ F ∈ Gs p e D, (r - 1) * (min 1 (gamma r s p c) * (if tr p e F = 0 then (1 : ℝ) else 0) -
      (if 1 ≤ tr p e F then c (tr p e F) / (r - 1).choose (tr p e F) else 0)) ≤
      ((r - 1 : ℕ) - (tr p e F : ℝ)) * (α (tr p e F) * (s - tr p e F)) - tr p e F * (α (tr p e F - 1) * (p - s + tr p e F)) := by
    intro F hF
    have j1 := S.tr_le F
    have j2 : tr p e F ≤ s := by have := S.piv_card (gs_piv hF); omega
    generalize tr p e F = j at j1 j2
    have rc : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have ch : (0 : ℝ) < (r - 1).choose j := by exact_mod_cast Nat.choose_pos j1
    -- the first part
    have f1 : ((r - 1 : ℕ) - (j : ℝ)) * α j = (r - 1) * (if j = r - 1 then 0 else Case2.Qt c Δ s (r - 1) j) / (r - 1).choose j := by
      by_cases hj : j = r - 1
      · rw [ite_eq_left hj, hj, sub_self]; simp
      · rw [ite_eq_right hj, hα', Case2.al]
        have e1 : (r - 1).choose j * (r - 1 - j) = (r - 1) * (r - 2).choose j := by
          have := Nat.choose_mul_succ_eq (r - 2) j
          rw [show r - 2 + 1 = r - 1 by omega] at this
          rw [mul_comm (r - 1)]; exact this.symm
        have e2 : ((r - 1).choose j : ℝ) * ((r - 1 : ℕ) - j) = (r - 1) * (r - 2).choose j := by
          have := congrArg (Nat.cast : ℕ → ℝ) e1
          push_cast [Nat.cast_sub j1] at this; rw [← rc]; exact this
        have e3 : (0 : ℝ) < (r - 2).choose j := by exact_mod_cast Nat.choose_pos (by omega)
        rw [eq_div_iff ch.ne', mul_div_assoc', div_mul_eq_mul_div, div_eq_iff e3.ne']
        linear_combination (Case2.Qt c Δ s (r - 1) j) * e2
    rcases Nat.lt_or_ge j 1 with h0 | h0
    · have h0 : j = 0 := by omega
      subst h0
      rw [← mul_assoc, f1, ite_eq_right (show ¬ 0 = r - 1 by omega)]
      simp only [ite_true, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, div_one, mul_one]
      rw [ite_eq_right (by omega), sub_zero, mul_assoc, hγ2]
    have f2 : (j : ℝ) * α (j - 1) = (r - 1) * Case2.Qt c Δ s (r - 1) (j - 1) / (r - 1).choose j := by
      rw [hα', Case2.al]
      have e1 := Nat.add_one_mul_choose_eq (r - 2) (j - 1)
      rw [show r - 2 + 1 = r - 1 by omega, show j - 1 + 1 = j by omega] at e1
      have e2 : ((r : ℝ) - 1) * (r - 2).choose (j - 1) = (r - 1).choose j * j := by
        have := congrArg (Nat.cast : ℕ → ℝ) e1
        rw [← rc]; push_cast at this; exact this
      have e3 : (0 : ℝ) < (r - 2).choose (j - 1) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [eq_div_iff ch.ne', mul_div_assoc', div_mul_eq_mul_div, div_eq_iff e3.ne']
      linear_combination (-Case2.Qt c Δ s (r - 1) (j - 1)) * e2
    have jR : (1 : ℝ) ≤ j := by exact_mod_cast h0
    have D0 := h.tau.2.2.1
    have hd : 0 < Δ + j - 1 := by linarith
    -- the recursion
    have rec' : Q c Δ s (r - 1) (j - 1) * (Δ + j - 1) = c j + (s - j) * Q c Δ s (r - 1) j := by
      rw [Q_rec c Δ h0 j1, div_mul_cancel₀ _ hd.ne', Nat.cast_sub j2]
    have q1 : (if j = r - 1 then 0 else Case2.Qt c Δ s (r - 1) j) = Q c Δ s (r - 1) j := by
      split_ifs with hj
      · rw [hj, Q_top]
      · rw [Case2.Qt, ite_eq_right (by omega)]
    have q2 : Case2.Qt c Δ s (r - 1) (j - 1) ≤ Q c Δ s (r - 1) (j - 1) := by
      rw [Case2.Qt]; split_ifs with hj
      · rw [hj]; exact min_le_left _ _
      · exact le_rfl
    have q3 : Case2.Qt c Δ s (r - 1) (j - 1) * (Δ + j - 1) ≤ c j + (s - j) * Q c Δ s (r - 1) j := by
      rw [← rec']; exact mul_le_mul_of_nonneg_right q2 hd.le
    rw [← mul_assoc, ← mul_assoc, f1, f2, q1, ite_eq_right (show j ≠ 0 by omega), ite_eq_left h0, mul_zero, zero_sub,
      show (p : ℝ) - s + j = Δ + j - 1 by rw [hΔ]; ring]
    have e4 : (r - 1) * Q c Δ s (r - 1) j / (r - 1).choose j * (s - j) -
        (r - 1) * Case2.Qt c Δ s (r - 1) (j - 1) / (r - 1).choose j * (Δ + j - 1) =
        (r - 1) * ((s - j) * Q c Δ s (r - 1) j - Case2.Qt c Δ s (r - 1) (j - 1) * (Δ + j - 1)) / (r - 1).choose j := by ring
    rw [e4, mul_neg, ← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right ch]
    have := mul_le_mul_of_nonneg_left q3 bR.le
    linarith
  have all := sum_le_sum term
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter] at all
  have e5 : ∑ F ∈ (Gs p e D).filter (fun F => tr p e F = 0), (1 : ℝ) = ((Gs p e D).filter fun F => tr p e F = 0).card := by simp
  rw [e5] at all
  refine ⟨?_, fun heq => ?_⟩
  · have := le_of_mul_le_mul_left (all.trans (k1.trans hR)) bR
    linarith
  obtain ⟨a1, a2⟩ := k2 (le_antisymm k1 (by
    refine hR.trans (le_trans (le_of_eq ?_) all)
    rw [heq]; ring))
  refine ⟨fun z hz F hF h' => ?_, fun z hz W hW hzW h' => ?_⟩
  · have h1 := a1 z hz F (mem_Gout.mpr ⟨hF, tr0_out h' hz⟩)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (p0 z hz F (mem_Gout.mpr ⟨hF, tr0_out h' hz⟩)).ne'
    · exact_mod_cast h2
  · have h1 := a2 z hz W (mem_Gin.mpr ⟨hW, hzW⟩)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (p1 z W (mem_Gin.mpr ⟨hW, hzW⟩)).ne'
    · exact_mod_cast h2

end Stage
end Ma
