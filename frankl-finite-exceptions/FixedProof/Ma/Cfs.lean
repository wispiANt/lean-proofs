module

public import FixedProof.Ma.FiveOne

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 5.1 for the numbers `c_j = C_j / w_s` of the layer. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- `3 C(r,u+i) ≤ C(r-2,i-1) C(r,u+1)` -/
theorem three_choose {u : ℕ} (hu : 1 ≤ u) (hi : 2 ≤ i) : 3 * r.choose (u + i) ≤ (r - 2).choose (i - 1) * r.choose (u + 1) := by
  by_cases hr : u + i ≤ r
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  have h1 := Nat.choose_mul (n := r) (k := u + i) (s := u + 1) (by omega)
  have h2 : (r - (u + 1)).choose (u + i - (u + 1)) ≤ (r - 2).choose (i - 1) := by
    rw [show u + i - (u + 1) = i - 1 by omega]; exact Nat.choose_le_choose _ (by omega)
  have h3 : 3 ≤ (u + i).choose (u + 1) := by
    rw [← Nat.choose_symm (show u + 1 ≤ u + i by omega), show u + i - (u + 1) = i - 1 by omega]
    have h4 : (u + i).choose 1 ≤ (u + i).choose (i - 1) := by
      rcases Nat.lt_or_ge (2 * (i - 1)) (u + i) with h | h
      · exact choose_mid (by omega) (by omega)
      · rw [← Nat.choose_symm (show i - 1 ≤ u + i by omega)]; exact choose_mid (by omega) (by omega)
    rw [Nat.choose_one_right] at h4; omega
  calc 3 * r.choose (u + i) ≤ (u + i).choose (u + 1) * r.choose (u + i) := Nat.mul_le_mul_right _ h3
    _ = r.choose (u + 1) * (r - (u + 1)).choose (u + i - (u + 1)) := by rw [mul_comm]; exact h1
    _ ≤ r.choose (u + 1) * (r - 2).choose (i - 1) := Nat.mul_le_mul_left _ h2
    _ = _ := mul_comm _ _

theorem cc_eq (w : ℕ → ℕ) (hi : 1 ≤ i) : cc r w s i = ∑ u ∈ Icc 1 r, r.choose (u + i) * w (s + u) := by
  have h1 : ∑ u ∈ Icc 1 r, r.choose (u + i) * w (s + u) = ∑ u ∈ (Icc 1 r).filter (fun u => u + i ≤ r), r.choose (u + i) * w (s + u) := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [h1, cc]
  refine sum_bij' (fun l _ => l - i) (fun u _ => u + i) (fun l hl => ?_) (fun u hu => ?_) (fun l hl => ?_) (fun u hu => ?_) fun l hl => ?_
  · simp only [mem_Icc, mem_filter] at hl ⊢; omega
  · simp only [mem_Icc, mem_filter] at hu ⊢; omega
  · simp only [mem_Icc] at hl; omega
  · omega
  · simp only [mem_Icc] at hl
    rw [show l - i + i = l by omega, show s + (l - i) = s + l - i by omega]

theorem cc_up (w : ℕ → ℕ) (hi : 2 ≤ i) : 3 * cc r w s i ≤ cc r w s 1 * (r - 2).choose (i - 1) := by
  rw [cc_eq w (by omega), cc_eq w le_rfl, mul_sum, sum_mul]
  refine sum_le_sum fun u hu => ?_
  have h := Nat.mul_le_mul_right (w (s + u)) (three_choose (r := r) (mem_Icc.mp hu).1 hi)
  calc _ = 3 * r.choose (u + i) * w (s + u) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Ma's `c_j` -/
noncomputable def cj (r t n d s j : ℕ) : ℝ := cc r (wt n d (t + r * s)) s j / wt n d (t + r * s) s

theorem Par.cj_low (h : Par r t n d) (hs : 1 ≤ s) (hm : t + r * s ≤ n) (hf : 0 < wt n d (t + r * s) s) (h2 : i ≤ r - 1) :
    (r.choose (i + 1) : ℝ) ≤ cj r t n d s i := by
  have hr := h.hr
  have hw : (0 : ℝ) < wt n d (t + r * s) s := by exact_mod_cast hf
  rw [cj, le_div_iff₀ hw]
  have h3 := h.wt_le hm (u := 1) le_rfl (by omega) hs
  have h4 : r.choose (i + 1) * wt n d (t + r * s) (s + (i + 1) - i) ≤ cc r (wt n d (t + r * s)) s i :=
    single_le_sum (f := fun l => r.choose l * wt n d (t + r * s) (s + l - i)) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [show s + (i + 1) - i = s + 1 by omega] at h4
  exact_mod_cast (Nat.mul_le_mul_left _ h3).trans h4

theorem Par.cf (h : Par r t n d) (hs : 1 ≤ s) (hm : t + r * s ≤ n) (hf : 0 < wt n d (t + r * s) s) : Cf r s (cj r t n d s) := by
  have hr := h.hr
  have hw : (0 : ℝ) < wt n d (t + r * s) s := by exact_mod_cast hf
  refine ⟨h.cj_low hs hm hf (i := 1) (by omega), fun hs2 => ?_, fun _ i _ h2 => h.cj_low hs hm hf h2, fun i h1 _ => ?_⟩
  · rw [cj, le_div_iff₀ hw]
    have h1 : (∑ l ∈ Icc 2 r, r.choose l) * wt n d (t + r * s) s ≤ cc r (wt n d (t + r * s)) s 1 := by
      rw [cc, sum_mul]
      refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ ?_
      obtain ⟨h3, h4⟩ := mem_Icc.mp hl
      rw [show s + l - 1 = s + (l - 1) by omega]
      refine h.wt_le hm (by omega) ?_ hs
      have : (r - 2) * 1 ≤ (r - 2) * (s - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : ∑ l ∈ Icc 2 r, r.choose l + (r + 1) = 2 ^ r := by
      rw [← Nat.sum_range_choose r]
      have e1 : range (r + 1) = insert 0 (insert 1 (Icc 2 r)) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [e1, sum_insert (by simp), sum_insert (by simp), Nat.choose_zero_right, Nat.choose_one_right]; ring
    have h3 : ((∑ l ∈ Icc 2 r, r.choose l : ℕ) : ℝ) = 2 ^ r - r - 1 := by
      have : ((∑ l ∈ Icc 2 r, r.choose l + (r + 1) : ℕ) : ℝ) = 2 ^ r := by rw [h2]; norm_num
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at this; linarith
    rw [← h3]; exact_mod_cast h1
  · rw [cj, cj, mul_div_assoc', div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    exact_mod_cast cc_up _ h1

/-- `γ` is loss over gain -/
theorem gamma_eq (h : Par r t n d) (hs : 1 ≤ s) (hf : 0 < wt n d (t + r * s) s) :
    Stage.gamma r s (t + r * (s - 1)) (cj r t n d s) * gain r t n d s = lossAt r t n d s := by
  have hw : (0 : ℝ) < wt n d (t + r * s) s := by exact_mod_cast hf
  have hc : (0 : ℝ) < (t + r * (s - 1)).choose s := by exact_mod_cast Nat.choose_pos (h.le_p hs)
  rw [lossAt, loss_eq, Stage.gamma, gain]
  push_cast
  have e1 : ∑ j ∈ Icc 1 (r - 1), cj r t n d s j * (if j ≤ s then ((t + r * (s - 1)).choose (s - j) : ℝ) else 0) =
      (∑ j ∈ Icc 1 (r - 1), (cc r (wt n d (t + r * s)) s j : ℝ) * (if j ≤ s then ((t + r * (s - 1)).choose (s - j) : ℝ) else 0)) / wt n d (t + r * s) s := by
    rw [sum_div]; exact sum_congr rfl fun j _ => by rw [cj]; ring
  rw [e1]
  field_simp

namespace Stage
variable {e : Fin n} {D : Family n}

/-- **Lemma 5.1** -/
theorem five_one (S : Stage r t m p s e D) {c : ℕ → ℝ} (hc : Cf r s c) (low : ∀ i ≤ r - 1, (r.choose (i + 1) : ℝ) ≤ c i) :
    min 1 (gamma r s p c) * ((Gs p e D).filter fun F => tr p e F = 0).card ≤ (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), c (tr p e F) / (r - 1).choose (tr p e F) ∧
    (min 1 (gamma r s p c) * ((Gs p e D).filter fun F => tr p e F = 0).card = (Rs p e D).card +
      ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), c (tr p e F) / (r - 1).choose (tr p e F) → NoFail p e D) := by
  have hr := S.G.hr; have hs := S.hs; have ht := S.G.ht
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have bR : (0 : ℝ) < r - 1 := by linarith
  have sR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpR := S.pR
  obtain ⟨o1, o2⟩ := S.case_one
  set N := (((Gs p e D).filter fun F => tr p e F = 0).card : ℝ) with hN
  set V := ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), c (tr p e F) / (r - 1).choose (tr p e F) with hV
  set V' := ∑ F ∈ (Gs p e D).filter (fun F => 1 ≤ tr p e F), (if tr p e F = 1 then ((p : ℝ) - s + 1) / s else tr p e F) with hV'
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have R0 : (0 : ℝ) ≤ (Rs p e D).card := Nat.cast_nonneg _
  have c1 : (3 : ℝ) ≤ c 1 := by
    refine le_trans ?_ hc.one
    have := Nat.choose_le_choose 2 hr
    exact_mod_cast this
  by_cases h1 : (p : ℝ) - s + 1 ≤ c 1 * s
  · -- `D ≤ c_1 s`
    have hVV : V' ≤ (r - 1) * V := by
      rw [hV, hV', mul_sum]
      refine sum_le_sum fun F hF => ?_
      have j0 := (mem_filter.mp hF).2
      have j1 := S.tr_le F
      generalize tr p e F = j at j0 j1
      have ch : (0 : ℝ) < (r - 1).choose j := by exact_mod_cast Nat.choose_pos j1
      split_ifs with h
      · subst h
        rw [Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ bR.ne', div_le_iff₀ (by linarith)]
        exact h1
      · rw [mul_div_assoc', le_div_iff₀ ch]
        have e1 := Nat.add_one_mul_choose_eq (r - 2) (j - 1)
        rw [show r - 2 + 1 = r - 1 by omega, show j - 1 + 1 = j by omega] at e1
        have e2 : ((r : ℝ) - 1) * (r - 2).choose (j - 1) = (r - 1).choose j * j := by
          have := congrArg (Nat.cast : ℕ → ℝ) e1
          push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at this; exact this
        have e3 : ((r - 2).choose (j - 1) : ℝ) ≤ c j := by
          refine le_trans ?_ (low j j1)
          have a1 := choose_two_down (r := r) (i := j) (by omega) j0
          have a2 : (r - 2).choose (j - 1) * (j * (j + 1)) ≤ r.choose (j + 1) * (j * (j + 1)) := by
            rw [a1, mul_comm]
            refine Nat.mul_le_mul_right _ ?_
            rw [mul_comm]; exact Nat.mul_le_mul (by omega) j1
          exact_mod_cast Nat.le_of_mul_le_mul_right a2 (Nat.mul_pos j0 (by omega))
        have := mul_le_mul_of_nonneg_left e3 bR.le
        linarith
    have hm1 : min 1 (gamma r s p c) * N ≤ N := by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (gamma r s p c)) N0; linarith
    have h3 : N ≤ (Rs p e D).card + V := le_of_mul_le_mul_left (by linarith) bR
    refine ⟨hm1.trans h3, fun h => o2 (le_antisymm o1 ?_)⟩
    have : N = (Rs p e D).card + V := le_antisymm h3 (h ▸ hm1)
    rw [this]; linarith
  push Not at h1
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · -- `s = 1`
    obtain rfl : s = 1 := by omega
    have hγ : gamma r 1 p c = c 1 / p := by
      rw [gamma, Nat.choose_one_right]
      congr 1
      rw [← sum_subset (singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 (r - 1))), sum_singleton]
      · simp
      · intro j hj hj'
        have a1 := (mem_Icc.mp hj).1
        rw [mem_singleton] at hj'
        rw [ite_eq_right (by omega), mul_zero]
    have pp : c 1 < p := by push_cast at h1; linarith
    have p0 : (0 : ℝ) < p := by linarith
    have hγ0 : 0 < gamma r 1 p c := by rw [hγ]; exact div_pos (by linarith) p0
    have hγ1 : gamma r 1 p c ≤ 1 := by rw [hγ, div_le_one p0]; exact pp.le
    rw [min_eq_right hγ1]
    have hVV : gamma r 1 p c * V' = (r - 1) * V := by
      rw [hV, hV', mul_sum, mul_sum]
      refine sum_congr rfl fun F hF => ?_
      obtain ⟨j2, j0⟩ := mem_filter.mp hF
      have j1 := S.piv_card (gs_piv j2)
      have : tr p e F = 1 := by omega
      rw [this, ite_eq_left rfl, Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ bR.ne', hγ]
      field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left o1 hγ0.le
    have h5 : gamma r 1 p c * (Rs p e D).card ≤ (Rs p e D).card := by
      have := mul_le_mul_of_nonneg_right hγ1 R0; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 bR.le
    refine ⟨le_of_mul_le_mul_left (by linarith) bR, fun h => o2 (le_antisymm o1 (le_of_mul_le_mul_left (?_ : gamma r 1 p c * _ ≤ gamma r 1 p c * _) hγ0))⟩
    have h7 : (r - 1) * (gamma r 1 p c * N) = (r - 1) * ((Rs p e D).card + V) := by rw [h]
    linarith
  · refine S.case_two ⟨hr, hs2, hc, ?_, h1⟩
    rw [hpR]; ring

end Stage
end Ma
