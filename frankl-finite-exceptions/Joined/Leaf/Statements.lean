module

public import Joined.Mean.DeltaMoment
public import Joined.Mean.Gain

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

/-- `v₀`. -/
noncomputable def baseVariance {a : Parameters} (b : Split a) (p : PrecisionScore a.n) : ℝ≥0 :=
  ((1 - 1 / (a.r:ℝ)) * p.scale^2 / b.K).toNNReal

namespace Tree

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- The variance `v` of the free labels at one outcome. -/
noncomputable def variance (t : Tree D X B p k) (x : D.Outcome) : ℝ≥0 :=
  nodeVariance (t.σ x.1) (t.τ x.2) p.coeff a.r b.P

/-- The mean of `Φ x T_j x_j` over the outcomes `x`, the free central row `j` and its private
continuation: `T_j` is the clipped cutoff, `x_j` the free centred score over `P`. -/
noncomputable def rowAverage (t : Tree D X B p k) (j : ℕ) (Φ : D.Outcome → ℤ → ℝ → ℝ) : ℝ :=
  ∑ x, D.mass x * 𝔼 Y ∈ (univ : Finset (Fin (D.Aᶜ.card))).powersetCard b.K,
    𝔼 V ∈ (univ : Finset (Fin ((univ.map D.label)ᶜ.card))).powersetCard
        (b.g - (t.recipients {j}).card),
      trialConditionalCutoff (-((10*k.Q*lowClip b : ℕ) : ℤ)) (lowClip b)
        (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows)
        (fun i => Φ x i (trialPartScore (nodeCentered (t.σ x.1) p.coeff)
          (nodeCentered (t.τ x.2) p.coeff) b.P Y V)) Y V

/-- `P·Eψ(T_j/P)` with `ψ` for `c_*`. -/
noncomputable def primitive (t : Tree D X B p k) (j : ℕ) : ℝ :=
  b.P * t.rowAverage j fun _ i _ => gaussPrim b.cStar ((i:ℝ)/b.P)

/-- `E[T_j √(1+4c_* v) exp(-4c_* x_j²/2)]` for a variance `v` which may depend on the outcome. -/
noncomputable def linearAt (t : Tree D X B p k) (v : D.Outcome → ℝ≥0) (j : ℕ) : ℝ :=
  t.rowAverage j fun x i s => (i:ℝ) * normalizedTilt (4*b.cStar) (v x) s

/-- `linearAt` with `v₀`. -/
noncomputable def linear (t : Tree D X B p k) (j : ℕ) : ℝ :=
  t.linearAt (fun _ => baseVariance b p) j

/-- Some cap law on the leaf `i` has mean at least `g` and the moment bound `T₀`. -/
def Attains (t : Tree D X B p k) (T₀ : ℝ) (i : RowVertex) (g : ℝ) : Prop :=
  ∃ cap : D.Outcome → AdjacentRankCap,
    g ≤ ∑ x, D.mass x * nodeEval (t.order x) (t.slots i.1 x) i.1.card (cap x) (fun z => (z:ℝ)) ∧
    (∑ x, D.mass x * nodeEval (t.order x) (t.slots i.1 x) i.1.card (cap x)
      (fun z => |(z:ℝ)|^(exponent i))) ≤ T₀*(if i.1.card = 3 then b.P else p.scale)^(exponent i)

theorem certified_iff (t : Tree D X B p k) (T₀ : ℝ) (goal : RowVertex → ℝ) :
    t.Certified T₀ goal ↔ ∀ i ∈ t.leaves, t.Attains T₀ i (goal i) := Iff.rfl

theorem Attains.mono {t : Tree D X B p k} {T₀ T₁ : ℝ} {i : RowVertex} {g : ℝ}
    (h : t.Attains T₀ i g) (hT : T₀ ≤ T₁) (hP : 0 ≤ b.P) (hS : 0 ≤ p.scale) :
    t.Attains T₁ i g := by
  obtain ⟨cap,h₁,h₂⟩ := h
  refine ⟨cap,h₁,h₂.trans (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg ?_ _))⟩
  split_ifs
  exacts [hP,hS]

/-- **The two laws of a pair leaf.** `g₁` belongs to the weight `F` of 32.3, `g₂` to `h_{4c_*}`.
`gain` is added to the second bound. -/
def PairGoals (t : Tree D X B p k) (κ T₀ loss gain : ℝ) (i : RowVertex) : Prop :=
  ∃ g₁ g₂ : ℝ, t.Attains T₀ i g₁ ∧ t.Attains T₀ i g₂ ∧
    meanFactor b p * (∑ j ∈ i.1, t.primitive j) - κ * (∑ j ∈ i.1, t.linear j) - loss ≤
      (1-κ) * g₁ ∧
    (∑ j ∈ i.1, t.linear j) + gain - loss ≤ g₂

end Tree

/-- The setting of a statement on one leaf: `R t i` for every fitting design with floor `β`,
every tree of (31.1) for it and every leaf with `n` rows. The variance parameter is 24. -/
def EveryLeaf (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (n : ℕ) (H₁ C β δ : ℝ) (Q : ℕ)
    (R : ∀ (i : ℕ) (X : Parts (Split.pure (s.params i) (K i)))
      (D : Design (Split.pure (s.params i) (K i))),
      Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,24⟩ → RowVertex → Prop) : Prop :=
  ∀ᶠ i in atTop, ∀ X : Parts (Split.pure (s.params i) (K i)),
    ScoreFacts (Split.pure (s.params i) (K i)) (s.family i) (p i) C →
    ∀ D : Design (Split.pure (s.params i) (K i)),
      D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ → D.Sorted →
    ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,24⟩, t.Good →
    ∀ j ∈ t.leaves, j.1.card = n → R i X D t j


def PairLeafGain (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) :
    Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/2 ∧
  ∀ H₁ C : ℝ, 0 ≤ H₁ → 1 ≤ C → ∃ A δ₁ : ℝ, 0 < A ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧
  ∀ δ, 0 < δ → δ < δ₁ → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q →
  ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η →
    EveryLeaf s K p 2 H₁ C β δ Q fun i _ D t j =>
      ∃ G : D.Outcome → ℝ, t.IsGain j G ∧
        t.PairGoals κ T₀ ((A*δ + η)*(p i).budget (Split.pure (s.params i) (K i)))
          (∑ x, D.mass x * G x) j

/-- **`PairLeaf`, the version without the gain.** -/
def PairLeaf (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/2 ∧
  ∀ H₁ C : ℝ, 0 ≤ H₁ → 1 ≤ C → ∃ A δ₁ : ℝ, 0 < A ∧ 0 < δ₁ ∧ δ₁ ≤ 1/20 ∧
  ∀ δ, 0 < δ → δ < δ₁ → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 12000 < Q → Even Q →
  ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ η : ℝ, 0 < η →
    EveryLeaf s K p 2 H₁ C β δ Q fun i _ _ t j =>
      t.PairGoals κ T₀ ((A*δ + η)*(p i).budget (Split.pure (s.params i) (K i))) 0 j

/-- **`TripleLeaf`** (32.7(b)): one law on the triple whose mean is the sum of the linear means
up to a multiple of the budget. The loss `U` may depend on everything but the sequence. -/
def TripleLeaf (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) :
    Prop :=
  ∀ β H₁ C : ℝ, 0 < β → β ≤ 1 → 0 ≤ H₁ → 1 ≤ C → ∀ δ, 0 < δ → δ < 1/20 →
  ∀ Q : ℕ, 12000 < Q → Even Q → ∃ U T₀ : ℝ, 0 ≤ U ∧ 1 ≤ T₀ ∧
    EveryLeaf s K p 3 H₁ C β δ Q fun i _ _ t j =>
      ∃ g : ℝ, t.Attains T₀ j g ∧
        (∑ l ∈ j.1, t.linear l) - U*(p i).budget (Split.pure (s.params i) (K i)) ≤ g


def VarianceStep (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n) :
    Prop :=
  ∀ β H₁ C : ℝ, 0 < β → β ≤ 1 → 0 ≤ H₁ → 1 ≤ C → ∀ δ, 0 < δ → δ < 1/20 →
  ∀ Q : ℕ, 12000 < Q → Even Q → ∀ η : ℝ, 0 < η →
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∀ X : Parts b, ScoreFacts b (s.family i) (p i) C →
      ∀ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ →
        D.Sorted →
      ∀ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,24⟩, t.Good →
        ∑ x, D.mass x * ((t.variance x : ℝ) - baseVariance b (p i))^2 ≤
          (η*(p i).budget b/(p i).scale)^2

/-- The version with the gain contains the one without. -/
theorem PairLeafGain.pairLeaf {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hl : PairLeafGain s K p) : PairLeaf s K p := by
  intro β hβ hβ'
  obtain ⟨κ,hκ,hκ',hl⟩ := hl β hβ hβ'
  refine ⟨κ,hκ,hκ',fun H₁ C hH hC => ?_⟩
  obtain ⟨A,δ₁,hA,hδ₁,hδ₁',hl⟩ := hl H₁ C hH hC
  refine ⟨A,δ₁,hA,hδ₁,hδ₁',fun δ hδ hδ' => ?_⟩
  obtain ⟨Q₀,hl⟩ := hl δ hδ hδ'
  refine ⟨Q₀,fun Q hQ hQ' he => ?_⟩
  obtain ⟨T₀,hT,hl⟩ := hl Q hQ hQ' he
  refine ⟨T₀,hT,fun η hη => ?_⟩
  obtain ⟨_,-,hF⟩ := long_facts h
  filter_upwards [hl η hη,hF 1 one_pos] with i hl hF X hX D hD hs t ht j hj hj'
  obtain ⟨G,hG,g₁,g₂,h₁,h₂,h₃,h₄⟩ := hl X hX D hD hs t ht j hj hj'
  have hP : 0 < (Split.pure (s.params i) (K i)).P :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hF.K_pos)
  refine ⟨g₁,g₂,h₁,h₂,h₃,le_trans ?_ h₄⟩
  have : 0 ≤ ∑ x, D.mass x * G x :=
    sum_nonneg fun x _ => mul_nonneg (ht.mass_nonneg x) (hG.nonneg hP x)
  linarith

end WindowMean
