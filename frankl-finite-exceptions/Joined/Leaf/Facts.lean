module

public import Joined.Leaf.Linear

@[expose] public section

/-! The facts about all rows of a tree which enter the sum over the leaves, eventually along
the sequence. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

/-- `c` bounds the changes, `η` the errors, `U` is the uniform linear mean. -/
structure RowFacts {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} (t : Tree D X B p k) (c η U : ℝ) (j : ℕ) : Prop where
  primitive : testMean b B p k.Q k.δ + D.rowShift X p.coeff (t.recipients {j}) - η*p.budget b ≤
    t.primitive j
  shift : |D.rowShift X p.coeff (t.recipients {j})| ≤ c*p.budget b
  linear : |t.linear j-U| ≤ c*p.budget b

/-- The setting shared by all rows of one design. -/
structure RowSetting {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} (t : Tree D X B p k) (C R C' η : ℝ) (j : ℕ) : Prop where
  row : ∃ r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b),
    RowInput r X p B k.δ C (R*p.budget b/p.scale) (R*p.budget b/b.P) ∧
    RowEstimate r X p B k.δ C' η

/-- The sizes along the sequence. -/
structure Sizes {a : Parameters} (b : Split a) (p : PrecisionScore a.n) : Prop where
  scale : 1 ≤ p.scale
  scale_le : p.scale ≤ b.P
  budget : 1 ≤ p.budget b
  budget_le : p.budget b ≤ p.scale
  star : 1 ≤ b.cStar ∧ b.cStar ≤ 6
  base : (baseVariance b p:ℝ) = (1-1/(a.r:ℝ))*p.scale^2/b.K
  base_le : (baseVariance b p:ℝ) ≤ 1
  P_sq : b.P^2 = b.K
  rows : 16 ≤ a.r
  inside : b.m ≤ a.n

theorem sizes_eventually {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    ∀ᶠ i in atTop, Sizes (Split.pure (s.params i) (K i)) (p i) := by
  have hL := h.2.2.2.2.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  filter_upwards [(node_short_growth h.1 h.2.2.1 h.2.2.2.2.1 hq hL).2,hL,long_scale_le hq 1 one_pos,
    hPT.eventually_ge_atTop 1,h.1.2.1.eventually_ge_atTop 16,
    location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1,location_feasible h.1 h.2.2.1 h.2.2.2.2.1]
    with i hg hL hSP hP hr hstar hfe
  obtain ⟨-,hU,hUD,-⟩ := hg
  set b := Split.pure (s.params i) (K i)
  change 1 ≤ (p i).budget b at hU
  change (p i).budget b ≤ b.P^(1/100:ℝ) at hUD
  change b.P^(99/100:ℝ) ≤ (p i).scale at hL
  have hPK : b.P^2 = b.K := hfe.2.2.2.1
  have hP₀ : 0 < b.P := by linarith
  have h₁ : (1:ℝ) ≤ b.P^(99/100:ℝ) := Real.one_le_rpow hP (by norm_num)
  have h₂ : b.P^(1/100:ℝ) ≤ b.P^(99/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  have hS : (p i).scale ≤ b.P := by simpa using hSP.2
  have hr₁ : 0 ≤ 1-1/((s.params i).r:ℝ) := by
    have : (1:ℝ) ≤ (s.params i).r := by exact_mod_cast (by omega : 1 ≤ (s.params i).r)
    rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr this
  have hr₂ : 1-1/((s.params i).r:ℝ) ≤ 1 := by
    have : 0 ≤ 1/((s.params i).r:ℝ) := by positivity
    linarith
  have hbase : (baseVariance b (p i):ℝ) = (1-1/((s.params i).r:ℝ))*(p i).scale^2/b.K :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨h₁.trans hL,hS,hU,(hUD.trans h₂).trans hL,hstar,hbase,?_,hPK,hr,hfe.1⟩
  rw [hbase,← hPK,div_le_one (by positivity)]
  calc _ ≤ 1*(p i).scale^2 := mul_le_mul_of_nonneg_right hr₂ (sq_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ hSP.1 hS 2

theorem row_setting {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    ∃ C C' : ℝ, 1 ≤ C ∧ ∀ C₀ β : ℝ, 1 ≤ C₀ → 0 < β → β ≤ 1 → ∃ R : ℝ, 1 ≤ R ∧
      ∀ (H₁ : ℝ) (Q : ℕ), 0 < Q → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        let b := Split.pure (s.params i) (K i)
        ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C₀ →
        ∀ (D : Design b) (z : ℕ), D.Fits z (p i).scale β (p i).coeff X.φ X.ψ → D.Sorted →
        ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C₀,H₁,24⟩, t.Good → ∀ j ∈ range (s.params i).r,
          RowSetting t C R C' η j := by
  obtain ⟨C,hC,hin⟩ := row_input h
  obtain ⟨C',-,hest⟩ := row_estimate h
  obtain ⟨C₁,-,hroom⟩ := design_room h
  refine ⟨C,C',hC,?_⟩
  intro C₀ β hC₀ hβ hβ'
  obtain ⟨R,hR,hin⟩ := hin C₀ β hC₀ hβ hβ'
  refine ⟨R,hR,?_⟩
  intro H₁ Q hQ δ hδ hδ' η hη
  filter_upwards [hin Q hQ δ hδ hδ',hest C₀ β hC₀ hβ hβ' Q hQ δ hδ hδ' η hη,hroom Q hQ 1 one_pos,
    h.1.2.1.eventually_ge_atTop (20*Q)] with i hin hest hroom hr
  intro b X hX D z hD hs t ht j hj
  obtain ⟨ρ,-,hroom⟩ := hroom
  obtain ⟨hshare,⟨r⟩⟩ := exists_row t ht rfl hD hroom ((Nat.le_div_iff_mul_le hQ).mpr hr) hj
  exact ⟨r,hin X hX D z hD hs _ hshare r,hest X hX D z hD hs _ hshare r⟩

/-- **All one-row facts.** `c` does not depend on `η`, `Q`, `δ`. -/
theorem row_facts {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    ∀ C₀ β : ℝ, 1 ≤ C₀ → 0 < β → β ≤ 1 → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (H₁ : ℝ) (Q : ℕ), 0 < Q → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        let b := Split.pure (s.params i) (K i)
        ∃ U : ℝ, ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C₀ →
        ∀ (D : Design b) (z : ℕ), D.Fits z (p i).scale β (p i).coeff X.φ X.ψ → D.Sorted →
        ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C₀,H₁,24⟩, t.Good → ∀ j ∈ range (s.params i).r,
          RowFacts t c η U j := by
  obtain ⟨C,C',hC,hset⟩ := row_setting h
  intro C₀ β hC₀ hβ hβ'
  obtain ⟨R,hR,hset⟩ := hset C₀ β hC₀ hβ hβ'
  refine ⟨55*(R^2*C),by positivity,?_⟩
  intro H₁ Q hQ δ hδ hδ' η hη
  filter_upwards [hset H₁ Q hQ δ hδ hδ' η hη,sizes_eventually h] with i hset hz
  intro b
  refine ⟨expectation (univ : Finset (ChainOrders b)) fun o =>
    (recoveryCutoff b (p i) (s.family i) Q δ o:ℝ)*
      normalizedTilt (4*b.cStar) (baseVariance b (p i)) (centralScore (p i) o/b.P),?_⟩
  intro X hX D z hD hs t ht j hj
  obtain ⟨r,hin,hest⟩ := hset X hX D z hD hs t ht j hj
  have hP : 0 < b.P := by linarith [hz.scale,hz.scale_le]
  have hS : 0 < (p i).scale := by linarith [hz.scale]
  have hm := mean_central ht hX r hz.inside hP hin.pos_w hin.pos_v hD.holes_sub hD.repeats_sub
  refine ⟨?_,?_,?_⟩
  · have h₁ := (abs_le.mp hest.shift).1
    rw [hm] at h₁
    have h₂ := row_average ht hX r hz.inside hin.pos_w hin.pos_v hD.holes_sub hD.repeats_sub
      fun u _ => gaussPrim b.cStar ((u:ℝ)/b.P)
    unfold Tree.primitive
    rw [h₂]
    linarith
  · rw [← hm]
    refine (central_small hin hC hR hS hz.budget).trans ?_
    have : R*C ≤ 55*(R^2*C) := by nlinarith [mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R*C)]
    exact mul_le_mul_of_nonneg_right this (by linarith [hz.budget])
  · have h₂ := row_average ht hX r hz.inside hin.pos_w hin.pos_v hD.holes_sub hD.repeats_sub
      fun u y => (u:ℝ)*normalizedTilt (4*b.cStar) (baseVariance b (p i)) y
    unfold Tree.linear Tree.linearAt
    rw [h₂]
    exact linear_near hin hC hR hS hz.budget hz.budget_le hz.scale_le (by linarith [hz.star.1])
      (by linarith [hz.star.2]) hz.base_le

end WindowMean
