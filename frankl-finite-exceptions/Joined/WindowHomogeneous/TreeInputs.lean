module

public import Joined.WindowHomogeneous.GainNode
public import Joined.WindowHomogeneous.TreeCount
public import Joined.WindowHomogeneous.TreeTop

@[expose] public section

/-! `TreeSum` and the adverse part of `SectionInputs` from the tree of 18.7. The gain of the pairs
of single rows enters through `PairNodes`. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {ε δ : ℝ}

/-- The mean of the leaf is at least `-o(1)`. -/
theorem leafCutoff_low (hs : s.Valid ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {q : ℕ} (hq : 0 < q) {ω : ℝ}
    (hω : 0 < ω) : ∀ᶠ i in atTop, -ω ≤ leafCutoff s (cut δ q) δ i := by
  obtain ⟨C,hC,hth⟩ := threshold_mean
  have hη := cut_pos hδ hq
  filter_upwards [rowMean_leafCutoff hs hδ hδ₁ hq 1 one_pos,eventually_good hs,
    hs.2.2.2.2.eventually (ge_mem_nhds (show 0 < ω/12 by linarith)),
    hs.2.2.2.1.eventually (ge_mem_nhds (show 0 < ω/(12*C) by positivity)),
    (xi_tendsto hs).eventually (ge_mem_nhds (show 0 < ω/24 by linarith))] with i h₁ h₂ h₃ h₄ h₅
  have k₁ : |s.average i (leaf s (cut δ q) δ i)-s.average i (s.threshold i)| ≤ ω/12 := by
    refine le_trans ?_ h₃
    unfold HomogeneousSequence.average
    rw [← avg_sub]
    exact (avg_abs_le _ _).trans (avg_mono fun X _ => leaf_sub_le hη hδ X)
  have k₂ := hth s i h₂
  have k₃ : C*s.tau i ≤ ω/12 := by
    calc _ ≤ C*(ω/(12*C)) := by gcongr
      _ = _ := by field_simp
  have k₄ : -(ω/6) ≤ leafMean s (cut δ q) δ i := by
    unfold leafMean
    linarith [(abs_le.mp k₁).1,(abs_le.mp k₂).1]
  have k₅ := sqrt_two_pi_bounds
  have k₆ : -(ω/2) ≤ Real.sqrt (2*Real.pi)*leafMean s (cut δ q) δ i := by
    rcases le_total 0 (leafMean s (cut δ q) δ i) with h | h
    · have : 0 ≤ Real.sqrt (2*Real.pi)*leafMean s (cut δ q) δ i := by positivity
      linarith
    · nlinarith
  have k₇ := (abs_le.mp h₁).1
  have k₈ : leafDiscrepancy s (cut δ q) δ i ≤ s.discrepancy i :=
    leafDiscrepancy_le hη (cut_le hδ hq) hδ₁
  have k₉ : s.discrepancy i ≤ s.xi i := by
    unfold HomogeneousSequence.xi
    have := tau_pos h₂
    have := projection_nonneg (s := s) (i := i)
    linarith [abs_nonneg (s.mu i)]
  have k₁₀ := (abs_le.mp (abs_cubic_le h₂)).2
  have k₁₁ : s.tau i ≤ s.xi i := tau_le_xi
  have k₁₂ : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
  have k₁₃ : 6*δ*leafDiscrepancy s (cut δ q) δ i ≤ 6*leafDiscrepancy s (cut δ q) δ i := by
    nlinarith
  linarith

theorem halfDrift_bounds {i : ℕ} (h : Good s i) :
    -(2*s.xi i) ≤ halfDrift s i ∧ halfDrift s i ≤ s.xi i := by
  have h₁ := abs_le.mp (abs_cubic_le h)
  have h₂ := pairCubic_le h
  have h₃ := pairCubic_nonneg (s := s) (i := i)
  have h₄ : s.tau i ≤ s.xi i := tau_le_xi
  have h₅ := tau_pos h
  unfold halfDrift
  constructor <;> linarith

/-- The nodes of 18.7 at pairs of single rows: the merge gains at least `c𝖦` beyond the drift. -/
def PairNodes (ε c : ℝ) (G : HomogeneousSequence → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ {s : HomogeneousSequence} {R η δ C₀ : ℝ} {B q : ℕ}, Tree s ε R η δ C₀ B q →
    NodeGain s ε R η δ C₀ q 2 fun i => halfDrift s i+c*G s η δ i

/-- The loss of the first groups per row, over the possible `q`. -/
def lossShare (ε δ C₀ : ℝ) (q₀ : ℕ) : ℝ :=
  (∑ q ∈ Finset.Ico q₀ (2*q₀), firstLoss ε δ C₀ 3 q)/q₀

theorem firstLoss_nonneg (hδ : 0 < δ) (C₀ : ℝ) (q : ℕ) : 0 ≤ firstLoss ε δ C₀ 3 q := by
  unfold firstLoss; positivity

theorem lossShare_ge (hδ : 0 < δ) {C₀ : ℝ} {q₀ q : ℕ} (hq₀ : 0 < q₀) (h : q₀ ≤ q)
    (h' : q < 2*q₀) : firstLoss ε δ C₀ 3 q ≤ q*lossShare ε δ C₀ q₀ := by
  have h₁ : (0:ℝ) < q₀ := by exact_mod_cast hq₀
  have h₂ : (q₀:ℝ) ≤ q := by exact_mod_cast h
  have h₃ : firstLoss ε δ C₀ 3 q ≤ ∑ q ∈ Finset.Ico q₀ (2*q₀), firstLoss ε δ C₀ 3 q :=
    Finset.single_le_sum (fun q _ => firstLoss_nonneg hδ C₀ q) (Finset.mem_Ico.mpr ⟨h,h'⟩)
  have h₄ : 0 ≤ lossShare ε δ C₀ q₀ :=
    div_nonneg (Finset.sum_nonneg fun q _ => firstLoss_nonneg hδ C₀ q) h₁.le
  calc _ ≤ q₀*lossShare ε δ C₀ q₀ := by unfold lossShare; rwa [mul_div_cancel₀ _ h₁.ne']
    _ ≤ _ := by gcongr

theorem lossShare_nonneg (hδ : 0 < δ) (C₀ : ℝ) (q₀ : ℕ) : 0 ≤ lossShare ε δ C₀ q₀ :=
  div_nonneg (Finset.sum_nonneg fun q _ => firstLoss_nonneg hδ C₀ q) (Nat.cast_nonneg _)

theorem lossShare_tendsto (hε : 0 < ε) (hδ : 0 < δ) (C₀ : ℝ) :
    Tendsto (lossShare ε δ C₀) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun q =>
    ha.trans_le (lossShare_nonneg hδ C₀ q),fun e he => ?_⟩
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((firstLoss_tendsto C₀ 3 hε hδ).eventually
    (ge_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop (max Q 1)] with q hq
  have h₁ : (0:ℝ) < q := by exact_mod_cast (le_max_right _ _).trans hq
  have h₂ : ∑ p ∈ Finset.Ico q (2*q), firstLoss ε δ C₀ 3 p ≤ q*(e/2) := by
    refine (Finset.sum_le_card_nsmul _ _ (e/2) fun p hp => hQ p
      (((le_max_left _ _).trans hq).trans (Finset.mem_Ico.mp hp).1)).trans (le_of_eq ?_)
    rw [Nat.card_Ico,nsmul_eq_mul]
    congr 2; omega
  unfold lossShare
  calc _ ≤ q*(e/2)/q := by gcongr
    _ = e/2 := by field_simp
    _ < e := by linarith

/-- **`TreeSum`** from the gain of the pairs of single rows. -/
theorem tree_sum (hε : 0 < ε) {c : ℝ} (hc : 0 < c)
    {G : HomogeneousSequence → ℝ → ℝ → ℕ → ℝ} (hG : ∀ s η δ i, 0 ≤ G s η δ i)
    (hsub : ∀ s φ η δ k, G (sub s φ) η δ k = G s η δ (φ k)) (hpair : PairNodes ε c G) :
    ∃ C₁ Q : ℝ, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ q₀ : ℕ, Q ≤ q₀ → 8 ≤ ε*q₀ →
      ∀ s : HomogeneousSequence, s.Valid ε →
        TreeSum (lossShare ε δ C₁ q₀) (c/3) s (leafCutoff s (cut δ q₀) δ)
          (G s (cut δ q₀) δ) := by
  obtain ⟨C₁,Q,hC₁,hQ,main⟩ := tree_top hε
  refine ⟨C₁,Q,fun {δ} hδ hδ₁ q₀ hq₀ hεq₀ s hs κ hκ => ?_⟩
  have hq₈ : 8 ≤ q₀ := by exact_mod_cast hQ.trans hq₀
  have ha := lossShare_nonneg (ε := ε) hδ C₁ q₀
  set a := lossShare ε δ C₁ q₀ with had
  have h := main hδ hδ₁ q₀ hq₀ hεq₀ s hs (fun i => leafCutoff s (cut δ q₀) δ i+halfDrift s i+
    c/3*G s (cut δ q₀) δ i-a*s.xi i) 1 zero_le_one ?_ ?_ κ hκ
  · filter_upwards [h] with i hi
    unfold halfDrift at hi
    linarith
  · intro ω hω
    filter_upwards [leafCutoff_low hs hδ hδ₁ (by omega : 0 < q₀) (half_pos hω),
      (xi_tendsto hs).eventually (ge_mem_nhds (show 0 < ω/2/(2+a) by positivity)),
      eventually_good hs] with i k₁ k₂ k₃
    have k₄ := (halfDrift_bounds k₃).1
    have k₅ : 0 ≤ c/3*G s (cut δ q₀) δ i := mul_nonneg (by positivity) (hG _ _ _ _)
    rw [le_div_iff₀ (by positivity)] at k₂
    linarith
  · intro φ hφ q B hq hq' T
    refine ⟨fun n i => if n = 2 then halfDrift (sub s φ) i+c*G (sub s φ) (cut δ q₀) δ i else
      halfDrift (sub s φ) i-lossOf ε δ C₁ q n*(sub s φ).xi i,fun n hn hnB hadm => ?_,
      fun n hn hnB hadm => ?_⟩
    · by_cases h2 : n = 2
      · subst h2; simp only [if_true]; exact hpair T
      · simp only [h2,if_false]; exact plain_node T hn hnB hadm
    · filter_upwards [eventually_good T.valid] with k hk
      have hx := xi_pos hk
      have hb := (halfDrift_bounds hk).2
      have hu : 0 ≤ c*G (sub s φ) (cut δ q₀) δ k := mul_nonneg hc.le (hG _ _ _ _)
      have hcount := total_lower (x := leafCutoff (sub s φ) (cut δ q₀) δ k)
        (D := halfDrift (sub s φ) k) (u := c*G (sub s φ) (cut δ q₀) δ k) (ω := -(a*(sub s φ).xi k))
        (q := q) (B := B) (f := fun m => if m = 2 then
          halfDrift (sub s φ) k+c*G (sub s φ) (cut δ q₀) δ k else
          halfDrift (sub s φ) k-lossOf ε δ C₁ q m*(sub s φ).xi k) (by omega) hu
        (by simp) (fun m _ _ _ h₁ h₂ => by
          have : lossOf ε δ C₁ q m = 0 := if_neg (by omega)
          rw [this]; split_ifs <;> linarith) (fun m hm _ => by
          rw [if_neg (by omega)]
          have e₁ : lossOf ε δ C₁ q m = firstLoss ε δ C₁ 3 q := if_pos hm
          have e₂ : firstLoss ε δ C₁ 3 q ≤ q*a := lossShare_ge hδ (by omega) hq hq'
          have e₃ : (q:ℝ)*a ≤ m*a := by
            have : (q:ℝ) ≤ m := by exact_mod_cast (by omega : q ≤ m)
            gcongr
          rw [e₁]
          have := mul_le_mul_of_nonneg_right (e₂.trans e₃) hx.le
          linarith) n hadm hnB
      rw [if_neg (by omega)] at hcount
      have e₁ : pairShare n = n/3 := by
        unfold pairShare; rw [if_neg (by omega),if_neg (by omega)]
      rw [e₁] at hcount
      refine le_trans (le_of_sub_nonneg ?_) hcount
      have e₂ : leafCutoff (sub s φ) (cut δ q₀) δ k = leafCutoff s (cut δ q₀) δ (φ k) := rfl
      have e₃ : halfDrift (sub s φ) k = halfDrift s (φ k) := rfl
      have e₄ : (sub s φ).xi k = s.xi (φ k) := rfl
      rw [hsub,e₂,e₃,e₄]
      rw [e₃,e₄] at hb
      nlinarith

end
end WindowHomogeneous
