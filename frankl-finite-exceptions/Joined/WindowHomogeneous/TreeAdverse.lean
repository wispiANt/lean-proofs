module

public import Joined.WindowHomogeneous.TreeInputs

@[expose] public section

/-! The second part of `SectionInputs`: with a tail `≥ c₁ξ` beyond `-b` the first groups gain. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

/-- A lower bound for the gain of a first group, for all `q₀ ≤ q < 2q₀`. -/
def advLow (ε x c₁ : ℝ) (q₀ : ℕ) : ℝ := adverseConst x c₁*((q₀:ℝ)^⌊ε*q₀/4⌋₊/(2*q₀)^4)

theorem adverseConst_pos {x c₁ : ℝ} (hx : 0 < x) (hc₁ : 0 < c₁) : 0 < adverseConst x c₁ := by
  unfold adverseConst; positivity

theorem advLow_le {ε x c₁ : ℝ} (hε : 0 < ε) (hx : 0 < x) (hc₁ : 0 < c₁) {q₀ q : ℕ} (hq₀ : 1 ≤ q₀)
    (h : q₀ ≤ q) (h' : q < 2*q₀) : advLow ε x c₁ q₀ ≤ advGain ε x c₁ q := by
  have hc := adverseConst_pos hx hc₁
  have h₁ : (1:ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have h₂ : (q₀:ℝ) ≤ q := by exact_mod_cast h
  have h₃ : (q:ℝ) ≤ 2*q₀ := by exact_mod_cast h'.le
  have h₄ : ⌊ε*q₀/4⌋₊ ≤ ⌊ε*q/4⌋₊ := Nat.floor_mono (by gcongr)
  have h₅ : (q₀:ℝ)^⌊ε*q₀/4⌋₊ ≤ (q:ℝ)^⌊ε*q/4⌋₊ :=
    (pow_le_pow_right₀ h₁ h₄).trans (pow_le_pow_left₀ (by linarith) h₂ _)
  have h₆ : (0:ℝ) < q := by linarith
  unfold advLow advGain
  gcongr

/-- The growth of the gain per row. -/
def advRate (ε x c₁ : ℝ) (q₀ : ℕ) : ℝ := (advLow ε x c₁ q₀-2)/(2*q₀)

theorem advRate_tendsto {ε x c₁ : ℝ} (hε : 0 < ε) (hx : 0 < x) (hc₁ : 0 < c₁) :
    Tendsto (fun q : ℕ => advRate ε x c₁ q/q) atTop atTop := by
  have hc := adverseConst_pos hx hc₁
  have hcast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun q : ℕ => adverseConst x c₁/32*(q:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hcast.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ h₀
  filter_upwards [eventually_ge_atTop 1,(hcast.const_mul_atTop hε).eventually_ge_atTop 28]
    with q hq hεq
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₇ : 7 ≤ ⌊ε*q/4⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h₂ : (q:ℝ)^7 ≤ (q:ℝ)^⌊ε*q/4⌋₊ := pow_le_pow_right₀ h₁ h₇
  have hq₀ : (0:ℝ) < q := by linarith
  have h₃ : adverseConst x c₁/16*(q:ℝ)^3 ≤ advLow ε x c₁ q := by
    calc adverseConst x c₁/16*(q:ℝ)^3 = adverseConst x c₁*((q:ℝ)^7/(2*q)^4) := by field_simp; ring
      _ ≤ _ := by unfold advLow; gcongr
  unfold advRate
  rw [div_div,le_div_iff₀ (by positivity)]
  have e : (adverseConst x c₁/32*(q:ℝ)-1)*(2*q*q) = adverseConst x c₁/16*(q:ℝ)^3-2*(q:ℝ)^2 := by
    ring
  rw [e]
  nlinarith

/-- **The adverse case of 18.9.** -/
theorem tree_adverse {ε : ℝ} (hε : 0 < ε) : ∃ C₁ Q : ℝ, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
    ∀ {b c₁ : ℝ}, 4*δ < b → b < 1 → 0 < c₁ → ∀ᶠ q₀ : ℕ in atTop, Q ≤ q₀ ∧
      ∀ s : HomogeneousSequence, s.Valid ε → (∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail b i) →
        ∀ᶠ i in atTop, leafCutoff s (cut δ q₀) δ i+(s.cubic i-s.pairCubic i)/2+
          advRate ε b c₁ q₀*s.xi i ≤ 2*s.xi i := by
  obtain ⟨C₁,Q,hC₁,hQ,main⟩ := tree_top hε
  refine ⟨C₁,Q,fun {δ} hδ hδ₁ {b c₁} hδb hb hc₁ => ?_⟩
  have hb₀ : 0 < b := by linarith
  have hcast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨Q₁,hQ₁⟩ := eventually_atTop.mp ((firstLoss_tendsto C₁ 3 hε hδ).eventually
    (ge_mem_nhds zero_lt_one))
  have hrate := (advRate_tendsto hε hb₀ hc₁).eventually_ge_atTop 0
  filter_upwards [hcast.eventually_ge_atTop Q,(hcast.const_mul_atTop hε).eventually_ge_atTop 8,
    hcast.eventually_ge_atTop (60/c₁+3),eventually_ge_atTop (max Q₁ 8),hrate]
    with q₀ hq₀ hεq₀ hqC hqQ hr
  refine ⟨hq₀,fun s hs ht => ?_⟩
  have hq₈ : 8 ≤ q₀ := (le_max_right _ _).trans hqQ
  have hqR : (8:ℝ) ≤ q₀ := by exact_mod_cast hq₈
  have hω : 0 ≤ advRate ε b c₁ q₀ := by
    have := mul_nonneg hr (by linarith : (0:ℝ) ≤ q₀)
    rwa [div_mul_cancel₀ _ (by linarith : (q₀:ℝ) ≠ 0)] at this
  set g := advRate ε b c₁ q₀ with hg
  have hgq : 2*(q₀:ℝ)*g = advLow ε b c₁ q₀-2 := by
    rw [hg]; unfold advRate; field_simp
  have h := main hδ hδ₁ q₀ hq₀ hεq₀ s hs (fun i => leafCutoff s (cut δ q₀) δ i+halfDrift s i+
    g*s.xi i) 1 zero_le_one ?_ ?_ 1 one_pos
  · filter_upwards [h,eventually_good hs] with i hi hgood
    have := xi_pos hgood
    unfold halfDrift at hi
    linarith
  · intro ω hω'
    filter_upwards [leafCutoff_low hs hδ hδ₁ (by omega : 0 < q₀) (half_pos hω'),
      (xi_tendsto hs).eventually (ge_mem_nhds (show 0 < ω/4 by positivity)),
      eventually_good hs] with i k₁ k₂ k₃
    have k₄ := (halfDrift_bounds k₃).1
    have k₅ : 0 ≤ g*s.xi i := mul_nonneg hω (xi_pos k₃).le
    linarith
  · intro φ hφ q B hq hq' T
    have hη := cut_pos hδ (by omega : 0 < q₀)
    have hqq : (q₀:ℝ) ≤ q := by exact_mod_cast hq
    have hqη : ((q:ℝ)+1)*cut δ q₀ ≤ δ/5 := by
      have h₂ : (q:ℝ)+1 ≤ 2*q₀ := by exact_mod_cast (by omega : q+1 ≤ 2*q₀)
      calc ((q:ℝ)+1)*cut δ q₀ ≤ 2*q₀*cut δ q₀ := by gcongr
        _ = δ/5 := by unfold cut; field_simp; ring
    refine ⟨fun n i => if n = q ∨ n = q+1 then halfDrift (sub s φ) i+
      (advGain ε b c₁ q-2*firstLoss ε δ C₁ 3 q)*(sub s φ).xi i else
      halfDrift (sub s φ) i-lossOf ε δ C₁ q n*(sub s φ).xi i,fun n hn hnB hadm => ?_,
      fun n hn hnB hadm => ?_⟩
    · by_cases h2 : n = q ∨ n = q+1
      · simp only [h2,if_true]
        exact first_gain_node T hε (hεq₀.trans (by gcongr)) hb₀ hb hc₁ (by linarith) hqη
          (hqC.trans hqq) (hφ.tendsto_atTop.eventually ht) h2 hnB
      · simp only [h2,if_false]; exact plain_node T hn hnB hadm
    · filter_upwards [eventually_good T.valid] with k hk
      have hx := xi_pos hk
      have hb' := (halfDrift_bounds hk).2
      have hcount := total_lower (x := leafCutoff (sub s φ) (cut δ q₀) δ k)
        (D := halfDrift (sub s φ) k) (u := 0) (ω := g*(sub s φ).xi k) (q := q) (B := B)
        (f := fun m => if m = q ∨ m = q+1 then halfDrift (sub s φ) k+
          (advGain ε b c₁ q-2*firstLoss ε δ C₁ 3 q)*(sub s φ).xi k else
          halfDrift (sub s φ) k-lossOf ε δ C₁ q m*(sub s φ).xi k) (by omega) le_rfl
        (by
          rw [if_neg (by omega)]
          have : lossOf ε δ C₁ q 2 = 0 := if_neg (by omega)
          rw [this]; linarith) (fun m _ _ _ h₁ h₂ => by
          rw [if_neg (by tauto)]
          have : lossOf ε δ C₁ q m = 0 := if_neg (by tauto)
          rw [this]; linarith) (fun m hm _ => by
          rw [if_pos hm]
          have e₁ : firstLoss ε δ C₁ 3 q ≤ 1 := hQ₁ q ((le_max_left _ _).trans (hqQ.trans hq))
          have e₂ := advLow_le hε hb₀ hc₁ (by omega : 1 ≤ q₀) hq hq'
          have e₃ : (m:ℝ)*g ≤ 2*q₀*g := by
            have : (m:ℝ) ≤ 2*q₀ := by exact_mod_cast (by omega : m ≤ 2*q₀)
            gcongr
          have := mul_le_mul_of_nonneg_right
            (show (m:ℝ)*g ≤ advGain ε b c₁ q-2*firstLoss ε δ C₁ 3 q by linarith) hx.le
          linarith) n hadm hnB
      rw [if_neg (by omega),mul_zero,add_zero] at hcount
      refine le_trans (le_of_sub_nonneg ?_) hcount
      have e₂ : leafCutoff (sub s φ) (cut δ q₀) δ k = leafCutoff s (cut δ q₀) δ (φ k) := rfl
      have e₃ : halfDrift (sub s φ) k = halfDrift s (φ k) := rfl
      have e₄ : (sub s φ).xi k = s.xi (φ k) := rfl
      rw [e₂,e₃,e₄]
      rw [e₃,e₄] at hb'
      nlinarith

/-- **`SectionInputs`** from the gain of the pairs of single rows and Proposition 17.1. -/
theorem section_inputs {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c)
    {G : HomogeneousSequence → ℝ → ℝ → ℕ → ℝ} (hG : ∀ s η δ i, 0 ≤ G s η δ i)
    (hsub : ∀ s φ η δ k, G (sub s φ) η δ k = G s η δ (φ k)) (hpair : PairNodes ε c G)
    (hgain : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1/10 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ q : ℕ, 1 ≤ q →
      ∀ s : HomogeneousSequence, s.Valid ε → PairGain C δ q s (G s (cut δ q) δ)) :
    SectionInputs ε := by
  obtain ⟨C,δ₀,hC,hδ₀,hδ₁,hgain⟩ := hgain
  obtain ⟨C₁,Q,hsum⟩ := tree_sum hε hc hG hsub hpair
  obtain ⟨C₂,Q₂,hadv⟩ := tree_adverse hε
  have hcast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrow {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {q : ℕ} (hq : 0 < q) {s : HomogeneousSequence}
      (hs : s.Valid ε) : RowMean (max C 6) δ q s (leafCutoff s (cut δ q) δ) := fun κ hκ =>
    (rowMean_leafCutoff hs hδ hδ' hq κ hκ).mono fun i hi => hi.trans (by
      have : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
      gcongr; exact le_max_right _ _)
  refine ⟨max C 6,c/3,δ₀,lt_max_of_lt_left hC,by positivity,hδ₀,hδ₁,fun δ hδ hδ' => ⟨?_,?_⟩⟩
  · refine ⟨lossShare ε δ C₁,lossShare_tendsto hε hδ C₁,?_⟩
    filter_upwards [hcast.eventually_ge_atTop Q,(hcast.const_mul_atTop hε).eventually_ge_atTop 8,
      eventually_ge_atTop 1] with q hq hεq hq₁ s hs
    refine ⟨leafCutoff s (cut δ q) δ,G s (cut δ q) δ,Eventually.of_forall fun i => hG _ _ _ _,
      hrow hδ (by linarith) (by omega) hs,fun κ hκ => ?_,
      hsum hδ (by linarith) q hq hεq s hs⟩
    filter_upwards [hgain δ hδ hδ' q hq₁ s hs κ hκ,eventually_good hs] with i hi hg
    refine hi.trans ?_
    have h₁ : 0 ≤ leafProjection s (cut δ q) δ i := by
      apply Real.sSup_nonneg
      rintro a ⟨w,-,rfl⟩
      exact sq_nonneg _
    have h₂ := tau_pos hg
    have h₃ : 0 ≤ δ*G s (cut δ q) δ i := mul_nonneg hδ.le (hG _ _ _ _)
    gcongr
    exact le_max_left _ _
  · intro b hb hb₁ c₁ hc₁
    refine ⟨advRate ε b c₁,advRate_tendsto hε (by linarith) hc₁,?_⟩
    filter_upwards [hadv hδ (by linarith) hb hb₁ hc₁,eventually_ge_atTop 1] with q hq hq₁ s hs ht
    exact ⟨leafCutoff s (cut δ q) δ,hrow hδ (by linarith) (by omega) hs,hq.2 s hs ht⟩

end
end WindowHomogeneous
