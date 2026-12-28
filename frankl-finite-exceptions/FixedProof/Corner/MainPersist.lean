module

public import FixedProof.Corner.MainStep

@[expose] public section

/-! Lemma 17: large drops persist. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

/-- moving the last but one label to the right -/
theorem plus_minus_swap {s : ℕ} {T : Finset (Finset ℕ)} (hd : DomC (s + 1 + 1) T) (hT : T ⊆ (range (s + 1 + 1)).powerset) :
    plus s (minus (s + 1) T) ⊆ minus s (plus (s + 1) T) := fun J hJ => by
  obtain ⟨h1, h2⟩ := mem_filter.mp hJ
  obtain ⟨h3, h4⟩ := mem_filter.mp h2
  have hJs := mem_powerset.mp h1
  have hs : s ∉ J := fun h => absurd (mem_range.mp (hJs h)) (lt_irrefl _)
  have hs1 : s + 1 ∉ J := fun h => absurd (mem_range.mp (hJs h)) (by omega)
  have hJ' : insert (s + 1) J ⊆ range (s + 1 + 1) := fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_range.mpr (by omega)
    · have := mem_range.mp (hJs hz); exact mem_range.mpr (by omega)
  refine mem_filter.mpr ⟨h1, mem_filter.mpr ⟨mem_powerset.mpr fun z hz => by have := mem_range.mp (hJs hz); exact mem_range.mpr (by omega), ?_⟩⟩
  refine hd _ h4 _ hJ' fun j hj => ?_
  unfold sz
  by_cases h : s < j
  · by_cases h' : s + 1 < j
    · rw [insert_inter_of_mem (mem_range.mpr h'), insert_inter_of_mem (mem_range.mpr h), card_insert_of_notMem (fun h => hs1 (mem_inter.mp h).1),
        card_insert_of_notMem (fun h => hs (mem_inter.mp h).1)]
    · rw [insert_inter_of_notMem (fun h => h' (mem_range.mp h))]
      exact card_le_card (inter_subset_inter_right (subset_insert _ _))
  · rw [insert_inter_of_notMem (fun h' => by have := mem_range.mp h'; omega)]
    exact card_le_card (inter_subset_inter_right (subset_insert _ _))

namespace Env
variable (E : Env δ C P)
include E

/-- a difference of `F` over a step of length `l` -/
theorem F_diff {m : ℕ} {D z l : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hl : P.Rk m (z - l)) (l0 : 0 ≤ l) :
    P.F m D z - P.F m D (z - l) ≤ 1.02 * l * P.W m D z := by
  have h1 := (E.log_growth hw hl hz (by linarith)).2
  have F0 := E.Fpos hw hz
  have F1 := E.Fpos hw hl
  have L0 := E.N.L0
  have hc := E.Ce'
  have h2 := (E.W_LF hw hz).2
  have h3 := Real.add_one_le_exp (Real.log (P.F m D (z - l)) - Real.log (P.F m D z))
  rw [Real.exp_sub, Real.exp_log F1, Real.exp_log F0, le_div_iff₀ F0] at h3
  have h4 : (1 + 3 * (C * P.et)) * P.L * (z - (z - l)) ≤ 1.001 * P.L * l := by
    rw [sub_sub_cancel]; gcongr; linarith
  have h5 := mul_le_mul_of_nonneg_right (h1.trans h4) F0.le
  have h6 := mul_le_mul_of_nonneg_left h2 l0
  have h7 := mul_nonneg l0 (E.K.Wpos hw hz).le
  linarith

/-- the influence of the last label is at most a little more than one layer -/
theorem F_diff_le {m : ℕ} {D z l : ℝ} (hw : P.Win m D) (hz : P.Rk m z) (hz1 : P.Rk m (z - 1)) (hl : P.Rk m (z - l)) (l1 : l ≤ 1 + C * P.chi) :
    P.F m D z - P.F m D (z - l) ≤ (1 + 3 * (C * P.chi)) * P.W m D z := by
  have W0 := E.K.Wpos hw hz
  have hchi := E.N.chi0
  have hC := E.K.C1
  have hCc : P.chi ≤ C * P.chi := le_mul_of_one_le_left hchi.le hC
  have h1 := (abs_le.mp (E.K.Fstep hw hz)).2
  have h2 : P.F m D (z - 1) - P.F m D (z - l) ≤ 1.1 * (C * P.chi) * P.W m D z := by
    rcases le_total l 1 with h | h
    · have := E.F_le hw hz1 hl (by linarith)
      have : 0 ≤ C * P.chi * P.W m D z := by have := E.C0; positivity
      linarith
    · have e : z - l = (z - 1) - (l - 1) := by ring
      have h3 := E.F_diff hw hz1 (l := l - 1) (by rw [← e]; exact hl) (by linarith)
      rw [← e] at h3
      have h4 : P.W m D (z - 1) ≤ 1.03 * P.W m D z := by
        have h5 := (E.W_LF hw hz1).1
        have h6 := (E.W_LF hw hz).2
        have h7 := mul_le_mul_of_nonneg_left (E.F_le hw hz1 hz (by linarith)) E.N.L0.le
        linarith
      have h8 : (l - 1) * P.W m D (z - 1) ≤ (C * P.chi) * (1.03 * P.W m D z) :=
        mul_le_mul (by linarith) h4 (E.K.Wpos hw hz1).le (by linarith)
      have : 0 ≤ C * P.chi * P.W m D z := by have := E.C0; positivity
      linarith
  have := mul_le_mul_of_nonneg_right hCc W0.le
  have : 0 ≤ C * P.chi * P.W m D z := by have := E.C0; positivity
  linarith

/-- the share of the next label -/
theorem share_low {s : ℕ} {D j : ℝ} (hw : P.Win s D) (hj : j ≤ P.x s + 2 * P.et * P.t + 3) : 1 / r ≤ (D - j) / (P.n - s) := by
  obtain ⟨-, -, a3, -⟩ := E.room hw
  have hr0 := P.r0
  rw [div_le_div_iff₀ hr0 a3, one_mul]
  have h1 : (P.n:ℝ) ≤ r * P.d := by exact_mod_cast P.hu
  have h2 : r * P.x s = s - P.t := by unfold Dat.x; field_simp
  have h3 := mul_le_mul_of_nonneg_left hj hr0.le
  have h4 := mul_le_mul_of_nonneg_left hw.2.1 hr0.le
  have hre : r * P.et ≤ 1 / 1000 := by
    have h5 : r * P.et ≤ r * (C * δ) := by
      have : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 E.N.d0.le
      exact mul_le_mul_of_nonneg_left (by linarith [E.N.et1]) hr0.le
    linarith [E.rCd]
  have h5 := mul_le_mul_of_nonneg_right hre P.t0.le
  have h6 : (r:ℝ) * 100 ≤ r * (P.et * P.t) := mul_le_mul_of_nonneg_left E.ett hr0.le
  have := P.t0
  linarith

theorem share_var {s : ℕ} {D j y : ℝ} (hw : P.Win s D) (hj : |j - y| ≤ 4 * P.et * P.t) :
    |(D - j) / (P.n - s) - (D - y) / (P.n - s)| ≤ 5 * P.et := by
  obtain ⟨-, -, a3, -⟩ := E.room hw
  have h1 : (D - j) / (P.n - s) - (D - y) / (P.n - s) = -(j - y) / (P.n - s) := by field_simp; ring
  rw [h1, abs_div, abs_neg, abs_of_pos a3, div_le_iff₀ a3]
  have h2 : 0.9 * (P.t:ℝ) ≤ P.n - s := by
    have h3 := E.N.nw
    have h4 := (abs_le.mp hw.1).2
    have h5 := E.N.tw
    have h6 : P.et * P.w ≤ 1 / 100 * P.w := mul_le_mul_of_nonneg_right (E.N.et1.trans E.N.d1) E.N.w0.le
    have h7 : (1 - 1 / 100) * P.w ≤ (1 - δ) * P.w := mul_le_mul_of_nonneg_right (by linarith [E.N.d1]) E.N.w0.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 E.N.et0.le
  linarith [mul_pos E.N.et0 P.t0]

end Env

/-- the numbers in the persistence argument -/
theorem persist_num {r β X Y W ρ e : ℝ} (hr : 3 ≤ r) (hW : 0 < W) (hβ : 1 / r ≤ β) (hβ' : β ≤ 3 / 4) (hX : X ≤ (1 + e) * W) (hY : Y ≤ (1 + e) * W)
    (h : (1 - ρ) * W ≤ (1 - β) * X + β * Y) (he : 0 ≤ e) (hρ : 0 ≤ ρ) (hs : 4 * r * (ρ + e) ≤ 1 / 10) : 0.9 * W ≤ X ∧ 0.9 * W ≤ Y := by
  have hr0 : 0 < r := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h1 : r * β ≥ 1 := by have := mul_le_mul_of_nonneg_left hβ hr0.le; rwa [mul_one_div_cancel hr0.ne'] at this
  have h2 : (1 - β) * X ≤ (1 - β) * ((1 + e) * W) := mul_le_mul_of_nonneg_left hX (by linarith)
  have h3 : β * Y ≤ β * ((1 + e) * W) := mul_le_mul_of_nonneg_left hY hβ0.le
  have h4 : (ρ + e) ≤ β * (1 / 10) := by
    have h5 : 4 * (ρ + e) ≤ β * (r * (4 * (ρ + e))) := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * (ρ + e) by linarith); linarith
    have h6 := mul_le_mul_of_nonneg_left hs hβ0.le
    linarith
  have h5 : ρ + e ≤ (1 - β) * (1 / 10) := by
    have : 12 * (ρ + e) ≤ 1 / 10 := by
      have := mul_le_mul_of_nonneg_right (show 12 ≤ 4 * r by linarith) (show 0 ≤ ρ + e by linarith); linarith
    linarith
  have k4 := mul_le_mul_of_nonneg_right h4 hW.le
  have k5 := mul_le_mul_of_nonneg_right h5 hW.le
  constructor
  · refine le_of_mul_le_mul_left ?_ (show 0 < 1 - β by linarith)
    have : 0 ≤ (1 - β) * e * W := mul_nonneg (mul_nonneg (by linarith) he) hW.le
    linarith
  · refine le_of_mul_le_mul_left ?_ hβ0
    have : 0 ≤ β * e * W := by positivity
    linarith

end Corner
