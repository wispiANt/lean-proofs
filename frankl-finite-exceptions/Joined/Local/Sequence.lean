module

public import Joined.Local.RowValid

@[expose] public section

/-! The chosen pairs along the sequence: the hypothesis `gain → 0` of the first stop. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowLocal

theorem trial_gain_nonneg {a : Parameters} (b : Split a) {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (u : Fin f.count) (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P : ℝ)
    {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) (test : ℤ → Row a.n → Prop) (N : ℕ) :
    0 ≤ trialGain b f u hm c P h test N := by
  classical
  refine sum_nonneg fun z _ => expect_nonneg fun o _ => ?_
  have := split_probability_mem (univ.filter fun o' : ChainOrders b => aggregateRow b hm o' z =
    aggregateRow b hm o z) ⟨o, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    (fun o' => h (score c ((chainOfOrders o').row (f.cutoff o' u)) / P - score c
      (aggregateRow b hm o' z \ (chainOfOrders o').row (f.cutoff o' u)) / P))
    (fun o' => test (z - f.cutoff o' u) (aggregateRow b hm o z \ (chainOfOrders o').row (f.cutoff o' u)))
    fun _ _ => hh _
  exact mul_nonneg this.1 (sub_nonneg.mpr this.2)

open Classical in
/-- A design with its tree, and a pair of rows in one leaf with the same number of designated labels,
whose gain is at most `ε` outside a set `bad` of outcomes of mass at most `ε`. -/
structure PairData (a : Parameters) (b : Split a) (B : Family a.n) (p : PrecisionScore a.n)
    (C H₁ ε : ℝ) where
  Q : ℕ
  δ : ℝ
  β : ℝ
  d : ℝ
  X : Parts b
  D : Design b
  t : Tree D X B p ⟨Q,12,δ,C,H₁,d⟩
  leaf : RowVertex
  i₁ : ℕ
  i₂ : ℕ
  /-- The number of designated labels of each of the two rows. -/
  z : ℕ
  bad : Finset D.Outcome
  Q_large : 12000 < Q
  Q_even : Even Q
  δ_pos : 0 < δ
  δ_small : δ < 1/20
  β_pos : 0 < β
  facts : ScoreFacts b B p C
  fits : D.Fits (rootOffset Q a.r) p.scale β p.coeff X.φ X.ψ
  good : t.Good
  mem : leaf ∈ t.leaves
  pair : leaf.1.card = 2
  mem₁ : i₁ ∈ leaf.1
  mem₂ : i₂ ∈ leaf.1
  ne : i₁ ≠ i₂
  z_le : 4 * z ≤ b.g
  size₁ : (t.recipients {i₁}).card = z
  size₂ : (t.recipients {i₂}).card = z
  valid : ∀ x, (leafTests t x z i₁).Valid ∧ (leafTests t x z i₂).Valid
  weight : ∀ x y, leafWeight t x y ∈ Set.Icc (0:ℝ) 2 ∧
    (|y| ≤ 4 → Real.exp (-256) ≤ leafWeight t x y)
  mass_nonneg : ∀ x, 0 ≤ D.mass x
  mass_one : ∑ x, D.mass x = 1
  bad_mass : ∑ x ∈ bad, D.mass x ≤ ε
  gain : ∀ x ∉ bad, ∀ N ≤ lowClip b + lowClip b, leafGain t z i₁ i₂ N x ≤ ε

theorem pair_data {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : GainInequality s K p fun _ _ => 0) :
    ∃ C H₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      Nonempty (PairData (s.params i) (Split.pure (s.params i) (K i)) (s.family i) (p i) C H₁ ε) := by
  classical
  obtain ⟨C, H₁, hP⟩ := pair_gain_small h hc hg
  refine ⟨C, H₁, fun ε hε => ?_⟩
  obtain ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, hP⟩ := hP ε hε
  filter_upwards [hP] with i hP
  obtain ⟨X, D, hX, hD, t, ht, hw, j, hj, hj2, i₁, h1, i₂, h2, hne, z, -, hz₁, hz₂, hle⟩ := hP
  refine ⟨⟨Q, δ, β, d, X, D, t, j, i₁, i₂, z, univ.filter fun x => ∃ N ≤ _, ε < leafGain t z i₁ i₂ N x,
    hQ, he, hδ, hδ', hβ, hX, hD, ht, hj, hj2, h1, h2, hne, ?_, hz₁, hz₂, fun x => ⟨?_, ?_⟩, hw,
    ht.mass_nonneg, ht.mass_one, hle, fun x hx N hN => ?_⟩⟩
  · rw [← hz₁]; exact ((ht.pools j hj).1 i₁ h1).1
  · have := leafTests_valid ht hX hj h1 x
    rwa [hz₁] at this
  · have := leafTests_valid ht hX hj h2 x
    rwa [hz₂] at this
  · by_contra hn
    exact hx (mem_filter.mpr ⟨mem_univ _, N, hN, not_le.mp hn⟩)

/-- Tolerances tending to zero for a property that holds eventually for each tolerance. -/
theorem exists_tolerance (q : ℝ → ℕ → Prop) (hmono : ∀ ε ε' i, ε ≤ ε' → q ε i → q ε' i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, q ε i) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop, q (ε i) i := by
  classical
  have h1 (n : ℕ) : ∃ N, ∀ i ≥ N, q (1 / ((n:ℝ) + 1)) i := eventually_atTop.mp (h _ (by positivity))
  choose N hN using h1
  let k (i : ℕ) : ℕ := Nat.findGreatest (fun n => ∀ m ≤ n, N m ≤ i) i
  have hk (n : ℕ) : ∀ᶠ i in atTop, n ≤ k i := by
    filter_upwards [eventually_ge_atTop (max n ((range (n+1)).sup N))] with i hi
    refine Nat.le_findGreatest ((le_max_left _ _).trans hi) fun m hm => ?_
    exact (le_sup (f := N) (mem_range.mpr (by omega))).trans ((le_max_right _ _).trans hi)
  have hkt : Tendsto k atTop atTop := tendsto_atTop.mpr hk
  refine ⟨fun i => 1 / ((k i : ℝ) + 1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hkt, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with i hi
  have h2 : ∀ m ≤ k i, N m ≤ i :=
    Nat.findGreatest_spec (P := fun n => ∀ m ≤ n, N m ≤ i) (Nat.zero_le i)
      fun m hm => by rw [Nat.le_zero.mp hm]; exact hi
  exact hN _ i (h2 _ le_rfl)


theorem pair_gain_tendsto {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : GainInequality s K p fun _ _ => 0) :
    ∃ (C H₁ : ℝ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧ ∃ i₀ : ℕ,
      ∃ E : (i : ℕ) → PairData (s.params (i₀+i)) (Split.pure (s.params (i₀+i)) (K (i₀+i)))
          (s.family (i₀+i)) (p (i₀+i)) C H₁ (ε i),
        ∀ (x : (i : ℕ) → (E i).D.Outcome) (N : ℕ → ℕ), (∀ᶠ i in atTop, x i ∉ (E i).bad) →
          (∀ᶠ i in atTop, N i ≤ lowClip (Split.pure (s.params (i₀+i)) (K (i₀+i)))) →
          Tendsto (fun i => trialGain (leafSplit (E i).D (E i).z)
            (leafTests (E i).t (x i) (E i).z (E i).i₁) (0 : Fin 1) (freeSpl_le _ _ _ _ _)
            (leafCoeff (E i).t (x i)) (leafSplit (E i).D (E i).z).P (leafWeight (E i).t (x i))
            (fun j X => (leafTests (E i).t (x i) (E i).z (E i).i₂).test (0 : Fin 1) j X = true) (N i)) atTop (𝓝 0) := by
  obtain ⟨C, H₁, hP⟩ := pair_data h hc hg
  obtain ⟨ε, hε, hε0, hq⟩ := exists_tolerance (fun ε i => Nonempty (PairData (s.params i)
    (Split.pure (s.params i) (K i)) (s.family i) (p i) C H₁ ε)) (fun ε ε' i hle ⟨E⟩ =>
      ⟨{ E with
          bad_mass := E.bad_mass.trans hle
          gain := fun x hx N hN => (E.gain x hx N hN).trans hle }⟩) hP
  obtain ⟨i₀, hq⟩ := eventually_atTop.mp hq
  have hs : Tendsto (fun i => ε (i₀ + i)) atTop (𝓝 0) :=
    hε0.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i i₀) tendsto_id)
  refine ⟨C, H₁, fun i => ε (i₀ + i), fun i => hε _, hs, i₀,
    fun i => (hq (i₀ + i) (Nat.le_add_right _ _)).some, fun x N hx hN => ?_⟩
  refine squeeze_zero' ?_ ?_ hs
  · refine Eventually.of_forall fun i => ?_
    exact trial_gain_nonneg _ _ _ _ _ _ (fun y => (PairData.weight _ _ y).1.1) _ _
  · filter_upwards [hx, hN] with i hx hN
    exact PairData.gain _ _ hx _ (by omega)

end WindowLocal
