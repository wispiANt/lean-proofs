module

public import Joined.Mean.LeafRow
public import Joined.NodeAllowedLeaf
public import Joined.NodeComparisonLimit
public import Joined.NodeLeafSizes
public import Joined.NodeVariance
public import Joined.PairFiniteInputs

@[expose] public section

/-! The law of a pair leaf with an allowed weight, and the sampling facts of the leaf. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs MeasureTheory
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

/-- The gain of a pair of central rows for any weight. -/
noncomputable def weightGain {m N : ℕ} (A₁ A₂ : Row m) (B₁ B₂ : Row N) (l h : ℤ) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ) (U V : ℤ → TrialOrders (Fin m) (Fin N) → ℤ) : ℝ :=
  ∑ z ∈ Icc (l+l) (h+h), 𝔼 c,
    splitProb ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) z
      (trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P F z) (U z) (V z) c *
    (1-splitProb ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) z
      (trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P F z) (U z) (V z) c)

theorem weightGain_nonneg {m N : ℕ} (A₁ A₂ : Row m) (B₁ B₂ : Row N) (l h : ℤ) (c₁ : Fin m → ℝ)
    (c₂ : Fin N → ℝ) {P : ℝ} (hP : 0 < P) {F : ℝ → ℝ → ℝ} {v : ℝ≥0} {M d : ℝ}
    (hF : AllowedWeight F v M d) (U V : ℤ → TrialOrders (Fin m) (Fin N) → ℤ) :
    0 ≤ weightGain A₁ A₂ B₁ B₂ l h c₁ c₂ P F U V := by
  have hd (z : ℤ) (c o : TrialOrders (Fin m) (Fin N)) (i : ℤ) :
      0 ≤ trialSplitWeight A₁ A₂ B₁ B₂ c₁ c₂ P F z c o i := by
    unfold trialSplitWeight trialRankWeight
    refine mul_nonneg hP.le (sub_nonneg.mpr ?_)
    refine monotone_of_deriv_nonneg (hF.2.1 _).2 (hF.2.2.1 _) ?_
    have : 0 ≤ 1/P := by positivity
    linarith
  refine sum_nonneg fun z _ => expect_nonneg fun c _ => ?_
  have h := splitProb_mem ((A₁.card : ℤ)+A₂.card+z) ((B₁.card : ℤ)+B₂.card-z) z _ (hd z) (U z) (V z) c
  exact mul_nonneg h.1 (sub_nonneg.mpr h.2)

/-- `b.P·e → 0` for the leaves of the tree. -/
noncomputable def leafError (P S : ℝ) : ℝ := sampleError (6*(2*(4*P^(1/100:ℝ))/P^2+1/P^2)) P S

/-- The leaf `j` has, for every allowed weight, a law with moment bound `T₀` whose mean is the
central primitive plus the gain, up to `η`. -/
def HasLaw {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} (t : Tree D X B p k) (j : RowVertex)
    (M decay T₀ η : ℝ) : Prop :=
  ∀ F : D.Outcome → ℝ → ℝ → ℝ, (∀ x, AllowedWeight (F x)
    ((contrastVariance (1/((a.r:ℝ)-1)) (t.variance x)).toNNReal) M decay) →
  ∃ (i₁ i₂ : ℕ) (A₁ A₂ : Row (D.Aᶜ.card)) (B₁ B₂ : Row ((univ.map D.label)ᶜ.card)),
    i₁ ∈ j.1 ∧ i₂ ∈ j.1 ∧ i₁ ≠ i₂ ∧ A₁.card = b.K ∧ A₂.card = b.K ∧
    B₁.card+(t.recipients {i₁}).card = b.g ∧ B₂.card+(t.recipients {i₂}).card = b.g ∧
    Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ ∧
    let l := -((10*k.Q*lowClip b : ℕ) : ℤ)
    let h := (lowClip b : ℤ)
    let test (x : D.Outcome) (j : ℕ) :=
      nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows
    let c₁ (x : D.Outcome) := nodeCentered (t.σ x.1) p.coeff
    let c₂ (x : D.Outcome) := nodeCentered (t.τ x.2) p.coeff
    ∃ U V : D.Outcome → ℤ → TrialOrders (Fin (D.Aᶜ.card)) (Fin ((univ.map D.label)ᶜ.card)) → ℤ,
      (∀ x, ∀ z ∈ Icc (l+l) (h+h), TrialReads A₁ B₁ true l h ((A₁.card : ℤ)+A₂.card+z)
        ((B₁.card : ℤ)+B₂.card-z) (test x i₁) (U x z)) ∧
      (∀ x, ∀ z ∈ Icc (l+l) (h+h), TrialReads A₂ B₂ false l h ((A₁.card : ℤ)+A₂.card+z)
        ((B₁.card : ℤ)+B₂.card-z) (test x i₂) (V x z)) ∧
      t.Attains T₀ j (∑ x, D.mass x*(trialCentralPrimitive A₁ A₂ B₁ B₂ l h (test x i₁) (test x i₂)
        (c₁ x) (c₂ x) b.P (F x)+weightGain A₁ A₂ B₁ B₂ l h (c₁ x) (c₂ x) b.P (F x) (U x) (V x))-η)

/-- **The law of one pair leaf**, along the sequence, for weights with common constants. -/
theorem leaf_law {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (H₁ C M decay δ : ℝ) (hH : 0 ≤ H₁) (hC : 0 ≤ C) (Q : ℕ) (hQ : 2 < Q) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C → ∀ D : Design b,
      ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,24⟩, t.Good → ∀ j ∈ t.leaves, j.1.card = 2 →
        HasLaw t j M decay T₀ η := by
  obtain ⟨J,H,C₂,key⟩ := node_allowed_leaf C 6 M decay hC (by norm_num)
  set cap : ℝ := 2^16*(2*(2*H₁+1)) with hcap
  have hcap₀ : 0 ≤ cap := by positivity
  refine ⟨max 1 ((1+cap)*(192*(4*max 1 M))),le_max_left _ _,?_⟩
  intro η hη
  have hPT := location_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  have hratio : Tendsto (fun i => (p i).scale/(Split.pure (s.params i) (K i)).P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((long_scale_le hq (ε/2) (by positivity)).and
      (hPT.eventually_ge_atTop 1))
    refine ⟨n,fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := hn i hi.le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h₁.1 (by linarith))]
    refine lt_of_le_of_lt ((div_le_iff₀ (by linarith)).mpr h₁.2) (by linarith)
  have hlim := node_comparison_limit atTop (fun i => (Split.pure (s.params i) (K i)).P)
    (fun i => (p i).scale) (fun i => 4*(Split.pure (s.params i) (K i)).P^(1/100:ℝ)) 6 (max 1 M)
    (1+(8*(M*(4*(2*C))^2)^4+128*(M*2)^4*
      (40322*Real.exp 4*(((2*C)^2)^2+(2*C)^2*(2*C)^2))/(1/(2*6))^4))
    (8*(2*C)*J/(1/(2*6))+4*M*(2*C)^2+800*J/(1/(2*6))^2) (10*(2*C)*J/(1/(2*6))) C₂ 0 0
    (8*(2*C)*H/(1/(2*6))+4*M*(2*C)^2+800*H/(1/(2*6))^2+10*(2*C)*H/(1/(2*6))) hPT hratio (by
      filter_upwards [eventually_power_gap hPT (show (1/100:ℝ) < 1 by norm_num) 4,
        hPT.eventually_ge_atTop 1] with i h₁ h₂
      rw [Real.rpow_one] at h₁
      exact ⟨by positivity,h₁⟩)
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < η/(1+cap) by positivity))] with i hE
  intro b X hX D t ht j hj hj2 F hall
  have hs := ht.scales
  norm_num at hs
  have hs₀ : NodeLeafScales (D.Aᶜ.card) ((univ.map D.label)ᶜ.card) (s.params i).r b.K b.g (lowClip b)
      (10*Q*lowClip b) b.P (p i).scale t.width (4*b.P^(1/100:ℝ)) 6 0 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,-,h₁₉⟩ := hs
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,by
      simp only [mul_zero,zero_mul]; positivity,h₁₉⟩
  obtain ⟨i₁,i₂,A₁,A₂,B₁,B₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,hF⟩ :=
    key D.mass ht.mass_nonneg ht.mass_one (fun x : D.Outcome => t.σ x.1) (fun x => t.τ x.2)
      (initialSegment (s.params i).n b.m) t.slots j.1 (fun l => (t.recipients {l}).card)
      (p i).coeff b.K b.g (lowClip b) (10*Q*lowClip b) Q 12 (p i).intercept δ (δ/(100*Q)) b.P
      (s.family i) hQ (p i).scale t.width (4*b.P^(1/100:ℝ)) (2*H₁+1) hs₀ hX.score hX.shifted
      hX.inside hX.outside hX.bound hX.energy hj2 (ht.pools j hj) (ht.moments j hj) F
  refine ⟨i₁,i₂,A₁,A₂,B₁,B₂,m₁,m₂,n₁₂,a₁,a₂,e₁,e₂,d₁,d₂,?_⟩
  intro l h' test c₁ c₂
  obtain ⟨-,-,-,w,hw,q,hq₁,hq₂⟩ := hF hall
  refine ⟨fun x => (w x).1,fun x => (w x).2,fun x => (hw x).1,fun x => (hw x).2,q,?_,?_⟩
  · refine le_trans ?_ hq₁
    refine sub_le_sub le_rfl ?_
    have h₁ := (lt_div_iff₀' (by positivity)).mp hE
    refine le_trans (le_of_eq ?_) h₁.le
    simp only [zero_mul,mul_zero,zero_div,add_zero,zero_add]
    rfl
  · have hx : Tree.exponent j = 3 := by simp [Tree.exponent,hj2]
    have h3 : j.1.card ≠ 3 := by omega
    rw [hx,ite_eq_right h3]
    refine hq₂.trans ?_
    refine mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ?_ _)
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h₁₆,-⟩ := hs₀
    linarith

/-- **The sampling facts of one pair leaf** at one outcome. -/
theorem leaf_facts {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
    {p : PrecisionScore a.n} {k : Constants} {t : Tree D X B p k} (ht : t.Good)
    (hf : ScoreFacts b B p k.C) (hC : 0 ≤ k.C) (hd : k.d = 24) {j : RowVertex} (hj : j ∈ t.leaves)
    {i₁ i₂ : ℕ} {A₁ A₂ : Row (D.Aᶜ.card)} {B₁ B₂ : Row ((univ.map D.label)ᶜ.card)}
    (m₁ : i₁ ∈ j.1) (m₂ : i₂ ∈ j.1) (n₁₂ : i₁ ≠ i₂) (a₁ : A₁.card = b.K) (a₂ : A₂.card = b.K)
    (e₁ : B₁.card+(t.recipients {i₁}).card = b.g) (e₂ : B₂.card+(t.recipients {i₂}).card = b.g)
    (d₁ : Disjoint A₁ A₂) (d₂ : Disjoint B₁ B₂) (x : D.Outcome) :
    PairFacts A₁ A₂ B₁ B₂ (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
      (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {i₁} x) (10*k.Q*lowClip b) t.rows)
      (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {i₂} x) (10*k.Q*lowClip b) t.rows)
      (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff) a.r
      (6*(2*(4*b.P^(1/100:ℝ))/b.P^2+1/b.P^2)) b.P p.scale (2*k.C) 12 (t.variance x) := by
  obtain ⟨hin,hdis,hfree,-,-,-⟩ := (ht.pools j hj).2.1 x
  have hp := (ht.pools j hj).1
  have pool (i) (hi : i ∈ j.1) : t.slots {i} x ⊆ t.slots j.1 x := by
    have := (ht.pools j hj).2.2 j.1 subset_rfl {i} (j.1 \ {i}) disjoint_sdiff
      (union_sdiff_of_subset (singleton_subset_iff.mpr hi)) x
    rw [this.1]; exact subset_union_left
  have test (i) (hi : i ∈ j.1) (A : Row (D.Aᶜ.card)) (E : Row ((univ.map D.label)ᶜ.card)) :
      TrialRankTest (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b) A E
        (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {i} x) (10*k.Q*lowClip b) t.rows) := by
    refine node_trial_test _ _ (initialSegment a.n b.m) _ hin ?_ ?_ _ _ _ _ _ _ _ _ _ hf.score
      hf.shifted _ _
    · exact disjoint_of_subset_left (union_subset_union subset_rfl (pool i hi)) hdis
    · exact disjoint_of_subset_right (pool i hi) (disjoint_union_left.mp hfree).2
  have hτ : univ.map (t.τ x.2) ⊆ (initialSegment a.n b.m)ᶜ := fun _ hy =>
    mem_compl.mpr (disjoint_left.mp (disjoint_union_left.mp hdis).1 hy)
  have hs := ht.scales
  have hs' := hs
  simp only [NodeLeafScales,Nat.cast_ofNat] at hs'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,-,h₈,h₉,-,-,-,-,-,-,h₁₆,h₁₇,h₁₈,h₁₉,-⟩ := hs'
  have hP : 0 < b.P := by linarith
  have hr : (1:ℝ) ≤ a.r := by exact_mod_cast (by omega : 1 ≤ a.r)
  obtain ⟨z₁,z₂,z₃,z₄,z₅,z₆,-⟩ := node_variance (t.σ x.1) (t.τ x.2) (initialSegment a.n b.m) hin hτ
    p.coeff hf.inside hf.outside a.r b.P p.scale k.C 24 hr hP hC (by norm_num) hf.bound hf.energy
    (hd ▸ h₁₈)
  have slot (i) (hi : i ∈ j.1) (E : Row ((univ.map D.label)ᶜ.card))
      (he : E.card+(t.recipients {i}).card = b.g) : E.card ≤ b.g ∧ ((b.g-E.card:ℕ):ℝ) ≤ t.width :=
    ⟨by omega,by rw [show b.g-E.card = (t.recipients {i}).card by omega]; exact (hp i hi).2.1⟩
  have hsz := node_leaf_sizes hs B₁.card B₂.card b.g (slot _ m₁ _ e₁) (slot _ m₂ _ e₂)
    ⟨le_rfl,by simpa using h₉⟩
  obtain ⟨hx,hy,-,-⟩ := hsz
  have l₀ : -((10*k.Q*lowClip b : ℕ) : ℤ) ≤ 0 := by omega
  have l₁ : (0:ℤ) ≤ lowClip b := by omega
  obtain ⟨-,-,-,-,-,-,hsam,-⟩ := pair_finite_inputs A₁ A₂ B₁ B₂ _ _ l₀ l₁ d₁ d₂ _ _
    (test i₁ m₁ A₁ B₁) (test i₂ m₂ A₂ B₂) a.r b.P (2*3) (2*(4*b.P^(1/100:ℝ))/b.P^2) p.scale (2*k.C)
    _ _ _ _ (t.variance x) (by rw [Fintype.card_fin,a₁,a₂]; exact hx)
    (by rw [Fintype.card_fin]; exact hy) h₁₇ z₃ z₄ z₅ z₆
  obtain ⟨s₁,s₂,s₃⟩ := hsam 0 (mem_Icc.mpr ⟨by omega,by omega⟩)
  have e₀ : (fun z : ℤ => (2*3:ℝ)*(2*(4*b.P^(1/100:ℝ))/b.P^2+(1+((z.natAbs:ℕ):ℝ))/b.P^2)) 0 =
      6*(2*(4*b.P^(1/100:ℝ))/b.P^2+1/b.P^2) := by simp; norm_num
  have e₃ : (2*(2*3):ℝ) = 12 := by norm_num
  rw [e₀] at s₁ s₂ s₃
  rw [e₃] at s₂ s₃
  simp only [add_zero,sub_zero,Int.toNat_natCast] at s₂ s₃
  have big (i) (hi : i ∈ j.1) (E : Row ((univ.map D.label)ᶜ.card))
      (he : E.card+(t.recipients {i}).card = b.g) :
      8*(10*k.Q*lowClip b) ≤ 2*E.card := by
    have : 4*(t.recipients {i}).card ≤ b.g := (hp i hi).1
    omega
  have rK : 16*b.K ≤ a.r*b.K := Nat.mul_le_mul_right _ h₁
  have rg : 16*b.g ≤ a.r*b.g := Nat.mul_le_mul_right _ h₁
  have fits (A : Row (D.Aᶜ.card)) (E : Row ((univ.map D.label)ᶜ.card)) (hA : A.card = b.K)
      (hE : E.card ≤ b.g) (hE' : 8*(10*k.Q*lowClip b) ≤ 2*E.card) :
      ∀ i ∈ Icc (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b), TrialFits A E i := by
    intro i hi
    obtain ⟨i₁,i₂⟩ := mem_Icc.mp hi
    have q₁ : (univ \ A).card = D.Aᶜ.card-b.K := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]
    have q₂ : (univ \ E).card = (univ.map D.label)ᶜ.card-E.card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    generalize 10*k.Q*lowClip b = m at *
    unfold TrialFits
    split_ifs
    · rw [q₁]; omega
    · rw [q₂,hA]; omega
  have err : 0 ≤ 6*(2*(4*b.P^(1/100:ℝ))/b.P^2+1/b.P^2) := by positivity
  refine ⟨d₁,d₂,⟨sum_nodeCentered _ _,sum_nodeCentered _ _,by exact_mod_cast (by omega : 13 ≤ a.r),
    ⟨err,s₁⟩,⟨by linarith,h₁₆,h₁₇⟩,s₂,s₃,?_,z₆⟩,
    ⟨l₀,l₁,fits _ _ a₁ (slot _ m₁ _ e₁).1 (big _ m₁ _ e₁),test _ m₁ _ _⟩,
    ⟨l₀,l₁,fits _ _ a₂ (slot _ m₂ _ e₂).1 (big _ m₂ _ e₂),test _ m₂ _ _⟩⟩
  have := (slot _ m₁ _ e₁).1
  have := (slot _ m₂ _ e₂).1
  simp only [Fintype.card_fin]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- The bias of the partner disappears along the sequence. -/
theorem leafError_tendsto {f : Filter ℕ} {P S : ℕ → ℝ} (hP : Tendsto P f atTop)
    (hS : Tendsto (fun i => S i/P i) f (𝓝 0)) (hS' : ∀ᶠ i in f, 0 ≤ S i ∧ S i ≤ P i) :
    Tendsto (fun i => P i*leafError (P i) (S i)) f (𝓝 0) := by
  have h₁ : Tendsto (fun i => 48*(P i)^(-(99/100):ℝ)+6*(1/P i)) f (𝓝 0) := by
    have a₁ := (tendsto_rpow_neg_atTop (show (0:ℝ) < 99/100 by norm_num)).comp hP
    have a₂ := (tendsto_inv_atTop_zero.comp hP)
    simpa using (a₁.const_mul 48).add (a₂.const_mul 6)
  have h₂ := hS.add h₁
  rw [add_zero] at h₂
  refine squeeze_zero' ?_ ?_ h₂
  · filter_upwards [hS',hP.eventually_ge_atTop 1] with i h₃ h₄
    have : 0 ≤ S i := h₃.1
    unfold leafError sampleError; positivity
  · filter_upwards [hS',hP.eventually_ge_atTop 1] with i h₃ h₄
    have p₀ : 0 < P i := by linarith
    have e₁ : (P i)^(1/100:ℝ) = (P i)^(-(99/100):ℝ)*P i := by
      rw [← Real.rpow_add_one p₀.ne']; norm_num
    have e₂ : P i*leafError (P i) (S i) =
        S i/P i+(48*(P i)^(-(99/100):ℝ)+6*(1/P i))*(S i/P i) := by
      unfold leafError sampleError
      rw [e₁]; field_simp; ring
    rw [e₂]
    have h₅ : S i/P i ≤ 1 := (div_le_one p₀).mpr h₃.2
    have h₆ : 0 ≤ 48*(P i)^(-(99/100):ℝ)+6*(1/P i) := by positivity
    linarith [mul_le_mul_of_nonneg_left h₅ h₆]

end WindowMean
