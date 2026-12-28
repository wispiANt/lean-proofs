module

public import Joined.Tree.PureTreeTailMean

@[expose] public section

/-! Copy of `Tree/PureRejectionTail.lean` with the threshold and `Stmt_22_4` as given data. -/

open Filter Finset Window WindowRanks
open scoped BigOperators Topology

namespace WindowCases

open WindowTree

set_option maxHeartbeats 900000 in
/-- The negative rank tail for the actual pure-split clips on the
uniform short rank window of §26.1. -/
theorem pure_rejection_tail_of (c₁ : ℝ) (hc₁ : 0 < c₁) (δ₀ : ℝ) (hδ : δ₀ ∈ Set.Ioo 0 1)
    (h22 : Stmt_22_4 c₁ δ₀) :
    ∀ p : ℕ, 3 ≤ p → ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
        let v i := Split.pure (s.params i) (K i)
        let w := ShortWidth s δ₀ K
        ∀ᶠ i in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ρ/(v i).H →
          (v i).reject (s.family i) k ≤ C*((w i/k)^p+(1+(v i).H*(w i)^2)/k) := by
  intro p hp
  obtain ⟨C,hC,hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 p (by omega)
  obtain ⟨q,J,A,B,γ,hq,hA,hB,hγ,hclose,htree⟩ := pure_tree_tail_mean c₁ δ₀ hc₁ hδ h22 p hp
  let η := min (1 : ℝ) c₁
  let C₀ : ℝ := 2*(1+6/η+32/η^2)
  have hη : 0 < η := lt_min zero_lt_one hc₁
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let ρ := min 1 (1/(16*C₀))
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  obtain ⟨C',hC',hind⟩ := actual_clipped_rank_tail q J p hq hp A γ C η hA hγ hC.le
    hη (min_le_left _ _) hclose
  have hBp : 1 ≤ B^p := one_le_pow₀ hB
  refine ⟨ρ,C'*B^p,hρ,hC'.trans (le_mul_of_one_le_right (by linarith : 0 ≤ C') hBp),?_⟩
  intro s K hset v w
  filter_upwards [eventual_clipped_rank_window c₁ δ₀ hc₁ s K hset,hpos s K hset,htree s K hset] with i
    ⟨hpop,hℓ,hH,hwindow⟩ ⟨hw,hupper,hpoint⟩ ht
  intro k hk hkr
  let a := s.params i
  let D := s.family i
  let R := ⌊ρ/(v i).H⌋₊
  have hR : (R : ℝ) ≤ ρ/(v i).H := Nat.floor_le (by positivity)
  have hkR : k ≤ R := Nat.le_floor hkr
  have hR' : (R : ℝ) ≤ 1/(16*C₀*(v i).H) := hR.trans (by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hH.le)
  have hR'' : (R : ℝ) ≤ 1/(v i).H := hR.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) hH.le)
  obtain ⟨hroom,hwidth⟩ := hwindow R hR'
  have hb := hset.1.1 i
  have hsize := hb.2.2.2.2.2.2 (K i) hpop.width_le
  let w' := B*w i
  have hw' : w i ≤ w' := le_mul_of_one_le_left (by linarith) hB
  have hupper' (L : ℕ) (hL : 0 < L) : (v i).upper D L ≤ C*(v i).W 0*w'*(w'/L)^p := by
    have hbase := hupper L hL
    refine hbase.trans ?_
    have hW : 0 ≤ (v i).W 0 := by unfold Split.W; positivity
    gcongr
  have hpoint' (j : ℕ) (hj : 1 ≤ j) (hr : (j : ℝ) ≤ 1/(v i).H) :
      (v i).p D j ≤ C*(w'/j)^p := by
    refine (hpoint j hj hr).trans ?_
    gcongr
  have he := hind a (K i) D hb.2.2.2.2.2.1 hb.2.2.2.2.1 hsize R w' (hw.trans hw')
    hpop.width_le hpop.count_le (le_trans (by decide : 1 ≤ 8) hpop.K_large) hℓ.le
    ((mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hpop.inside_gap)
    hpop.relative_g (hpop.relative_g.trans hpop.outside_gap) hroom hwidth hupper' hpoint'
    (fun j hj hjR hjs hjq =>
      (ht hpop.width_le j hj ((Nat.cast_le.mpr hjR).trans hR'') hjs hjq).trans (by
        have h : 0 ≤ A*((v i).H*w'^2) := by positivity
        nlinarith only [h])) k hk hkR
  refine he.trans ?_
  have hBp₂ : B^2 ≤ B^p := pow_le_pow_right₀ hB (by omega)
  have he₁ : (w'/k)^p = B^p*(w i/k)^p := by
    rw [show w'/k = B*(w i/k) by dsimp only [w']; ring,mul_pow]
  have he₂ : 1+(v i).H*w'^2 ≤ B^p*(1+(v i).H*(w i)^2) := by
    dsimp only [w']
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hBp₂ (show 0 ≤ (v i).H*(w i)^2 by positivity)
    nlinarith only [hh,hBp]
  calc
    _ ≤ C'*(B^p*(w i/k)^p+(B^p*(1+(v i).H*(w i)^2))/k) :=
      mul_le_mul_of_nonneg_left (add_le_add he₁.le
        (div_le_div_of_nonneg_right he₂ (by positivity))) (by linarith)
    _ = _ := by ring

end WindowCases
