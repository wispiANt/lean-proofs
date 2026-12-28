module

public import Joined.Local.EqualPairs
public import Joined.Local.FreeTree
public import Joined.Local.Weight

@[expose] public section

/-! Selection of a pair of rows with small gain from the averaged gain of (33.2). -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong WindowMean Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowLocal

section Leaf
variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- The split of the free labels for rows which receive `z` designated labels each. -/
abbrev leafSplit (D : Design b) (z : ℕ) :
    Split (freePar a.r D.Aᶜ.card (univ.map D.label)ᶜ.card b.K (b.g - z)) :=
  freeSpl a.r D.Aᶜ.card (univ.map D.label)ᶜ.card b.K (b.g - z)

/-- The test of row `j` on the free labels of the outcome `x`. -/
noncomputable def leafTest (t : Tree D X B p k) (x : D.Outcome) (j : ℕ) :
    ℤ → Row (D.Aᶜ.card + (univ.map D.label)ᶜ.card) → Bool :=
  rowTest (t.σ x.1) (t.τ x.2) (t.slots {j} x) t.rows (10*k.Q*lowClip b) (lowClip b)

/-- The private tests of row `j`, clipped at `-10 Q lowClip` and `lowClip`. -/
noncomputable def leafTests (t : Tree D X B p k) (x : D.Outcome) (z j : ℕ) :
    PrivateRankTests (leafSplit D z) (10*k.Q*lowClip b) (lowClip b) :=
  rowTests a.r b.K (b.g - z) (t.σ x.1) (t.τ x.2) (t.slots {j} x) t.rows _ _

/-- The coefficients centered on the two parts of the free labels. -/
noncomputable def leafCoeff (t : Tree D X B p k) (x : D.Outcome) :
    Fin (D.Aᶜ.card + (univ.map D.label)ᶜ.card) → ℝ :=
  freeJoin (nodeCentered (t.σ x.1) p.coeff) (nodeCentered (t.τ x.2) p.coeff)

/-- The weight of the trial in (33.2). -/
noncomputable def leafWeight (t : Tree D X B p k) (x : D.Outcome) : ℝ → ℝ :=
  contrastWeight (1/((a.r:ℝ)-1)) (4*b.cStar) (nodeVariance (t.σ x.1) (t.τ x.2) p.coeff a.r b.P)


noncomputable def leafGain (t : Tree D X B p k) (z i₁ i₂ : ℕ) (N : ℕ) (x : D.Outcome) : ℝ :=
  trialGain (leafSplit D z) (leafTests t x z i₁) (0 : Fin 1) (freeSpl_le _ _ _ _ _) (leafCoeff t x)
    (leafSplit D z).P (leafWeight t x)
    (fun j X => (leafTests t x z i₂).test (0 : Fin 1) j X = true) N

/-- The clip below plays no role for the offsets which the trial reads. -/
theorem trialGain_clipped {a : Parameters} (b : Split a) {M L : ℕ} (f : PrivateRankTests b M L)
    (u : Fin f.count) (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P : ℝ) (h : ℝ → ℝ) (G : ℤ → Row a.n → Bool)
    {N : ℕ} (hN : N + L ≤ M) (hG : ∀ j X, (L : ℤ) < j → G j X ≠ true) :
    trialGain b f u hm c P h (fun j X => G j X = true) N =
      trialGain b f u hm c P h (clippedTest (-(M:ℤ)) L G) N := by
  classical
  have hp (z : ℤ) (hz : z ∈ Icc (-(N:ℤ)) N) (A : Row a.n) :
      trialProbability b f u hm c P h (fun j X => G j X = true) z A =
        trialProbability b f u hm c P h (clippedTest (-(M:ℤ)) L G) z A := by
    unfold trialProbability
    dsimp only
    congr 1
    funext o
    have h1 := (clippedCutoff_bounds (-(M:ℤ)) L (by omega)
      (fun j => f.test u j ((chainOfOrders o).row j) = true)).2
    have h2 : f.cutoff o u ≤ L := h1
    have h3 := mem_Icc.mp hz
    refine propext ⟨fun h4 => Or.inr ⟨?_, h4⟩, fun h4 => ?_⟩
    · by_contra h5
      exact hG _ _ (not_le.mp h5) h4
    · rcases h4 with h4 | h4
      · omega
      · exact h4.2
  unfold trialGain
  exact sum_congr rfl fun z hz => expect_congr rfl fun o _ => by rw [hp z hz]


theorem leaf_gain_le {t : Tree D X B p k} {i : RowVertex} {G : D.Outcome → ℝ} (hG : t.IsGain i G)
    (hs : SameSlots t i) (hP : 0 < b.P) (hQ : 0 < k.Q) :
    ∃ i₁ ∈ i.1, ∃ i₂ ∈ i.1, i₁ ≠ i₂ ∧ ∃ z ≤ b.g, (t.recipients {i₁}).card = z ∧
      (t.recipients {i₂}).card = z ∧
      ∀ x, ∀ N ≤ lowClip b + lowClip b, leafGain t z i₁ i₂ N x ≤ G x := by
  obtain ⟨i₁, i₂, A₁, A₂, B₁, B₂, h1, h2, hne, hA₁, hA₂, hB₁, hB₂, -, -, h⟩ := hG
  have hz := hs i₁ h1 i₂ h2
  refine ⟨i₁, h1, i₂, h2, hne, (t.recipients {i₁}).card, by omega, rfl, hz.symm, fun x N hN => ?_⟩
  obtain ⟨U, V, hU, hV, he⟩ := h x
  rw [he]
  have hle : lowClip b ≤ 10*k.Q*lowClip b := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : lowClip b + lowClip b + lowClip b ≤ 10*k.Q*lowClip b := by nlinarith
  refine (trialGain_clipped (leafSplit D _) (leafTests t x _ i₁) (0 : Fin 1) (freeSpl_le _ _ _ _ _)
    (leafCoeff t x) _ (leafWeight t x) (leafTest t x i₂) (by omega) fun j X hj h => ?_).trans_le ?_
  · have h4 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h
    rcases h4 with h4 | h4 <;> omega
  refine trial_gain_le_cast (b := leafSplit D _) (freeSpl_N _ _ _ _ _) (freeSpl_le _ _ _ _ _)
    (leafTests t x _ i₁) (0 : Fin 1) hA₁ hA₂ ?_ ?_ hP (leafCoeff t x)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (fun y => join_inside _ _ y) (fun y => join_outside _ _ y)
    (fun j hj Y Z => rowTest_pair _ _ _ _ (mem_Icc.mp hj).2 Y Z)
    (fun j hj Y Z => rowTest_pair _ _ _ _ (mem_Icc.mp hj).2 Y Z) hU hV ⟨by omega, by omega⟩
  · rw [freeSpl_g]; omega
  · rw [freeSpl_g]; omega

open Classical in
set_option maxHeartbeats 1600000 in
/-- **Selection at one index.** Some pair of rows with equal sizes has gain at most `l` outside a set of
outcomes of mass at most `4 η / l`. -/
theorem choose_pair {t : Tree D X B p k} (ht : t.Good) (hP : 0 < b.P) (hk : 0 < k.Q)
    (hr : 16 ≤ a.r) (hq : 20 ≤ a.r / k.Q) {G : RowVertex → D.Outcome → ℝ}
    (hG : ∀ j ∈ t.leaves, j.1.card = 2 → t.IsGain j (G j)) {η l : ℝ} (hη : t.totalGain G ≤ η)
    (hl : 0 < l) :
    ∃ i ∈ t.leaves, i.1.card = 2 ∧ ∃ i₁ ∈ i.1, ∃ i₂ ∈ i.1, i₁ ≠ i₂ ∧ ∃ z ≤ b.g,
      (t.recipients {i₁}).card = z ∧ (t.recipients {i₂}).card = z ∧
      ∑ x with ∃ N ≤ lowClip b + lowClip b, l < leafGain t z i₁ i₂ N x, D.mass x ≤ 4 * η / l := by
  have hpos (i) (hi : i ∈ t.leaves.filter fun i => i.1.card = 2) (x) : 0 ≤ G i x :=
    (hG i (mem_filter.mp hi).1 (mem_filter.mp hi).2).nonneg hP x
  obtain ⟨i, hi, hle⟩ := choose_leaf (t.leaves.filter fun i => i.1.card = 2)
    (t.leaves.filter fun i => i.1.card = 2 ∧ SameSlots t i)
    (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩) D.mass
    ht.mass_nonneg G hpos (by omega : 0 < a.r) (many_equal_pairs ht hr hq) hη
  obtain ⟨hi, hc, hs⟩ := mem_filter.mp hi
  obtain ⟨i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, hN⟩ := leaf_gain_le (hG i hi hc) hs hP hk
  refine ⟨i, hi, hc, i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, ?_⟩
  have hm := mass_markov D.mass (G i) ht.mass_nonneg (hpos i (mem_filter.mpr ⟨hi, hc⟩)) hl hle
  suffices hsub : (univ.filter fun x => ∃ N ≤ lowClip b + lowClip b, l < leafGain t z i₁ i₂ N x) ⊆
      univ.filter fun x => l < G i x by
    exact (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ht.mass_nonneg x).trans hm
  intro x hx
  obtain ⟨N, hN', hx⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, hx.trans_le (hN x N hN')⟩

end Leaf

open Classical in
/-- **(33.3), (33.4)(b) in the form of the first stop.** If the averaged gain is small, some pair of rows
with the same number of designated labels has gain at most `ε` in the sense of `trialGain`, outside a
set of outcomes of mass at most `ε`. The weight has values in `[0,2]` and is at least `exp (-256)` on
`[-4,4]`. -/
theorem pair_gain_small {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hc : Tendsto (slopeCost s K p) atTop (𝓝 0)) (hg : GainInequality s K p fun _ _ => 0) :
    ∃ C H₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (δ β d : ℝ) (Q : ℕ), 0 < δ ∧ δ < 1/20 ∧ 12000 < Q ∧ Even Q ∧
      0 < β ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      ∃ (X : Parts b) (D : Design b), ScoreFacts b (s.family i) (p i) C ∧
        D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧
      ∃ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good ∧
        (∀ x y, leafWeight t x y ∈ Set.Icc (0:ℝ) 2 ∧
          (|y| ≤ 4 → Real.exp (-256) ≤ leafWeight t x y)) ∧
      ∃ j ∈ t.leaves, j.1.card = 2 ∧ ∃ i₁ ∈ j.1, ∃ i₂ ∈ j.1, i₁ ≠ i₂ ∧ ∃ z ≤ b.g,
        (t.recipients {i₁}).card = z ∧ (t.recipients {i₂}).card = z ∧
        ∑ x with ∃ N ≤ lowClip b + lowClip b, ε < leafGain t z i₁ i₂ N x, D.mass x ≤ ε := by
  obtain ⟨C, H₁, hg⟩ := gain_small h hc hg
  refine ⟨C, H₁, fun ε hε => ?_⟩
  obtain ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, hg⟩ := hg (ε^2/4) (by positivity)
  refine ⟨δ, β, d, Q, hδ, hδ', hQ, he, hβ, ?_⟩
  obtain ⟨_, -, hF⟩ := long_facts h
  filter_upwards [hg, hF (1/96) (by norm_num), h.1.2.1.eventually_ge_atTop (20*Q),
    location_cStar_bounds h.1 h.2.2.1 h.2.2.2.2.1] with i hg hF hr hcs b
  obtain ⟨X, D, hX, hD, t, G, ht, hG, hη⟩ := hg
  have hP : 0 < b.P := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hF.K_pos)
  have hr' : 20*Q ≤ (s.params i).r := by exact_mod_cast hr
  have hr1 : (240000:ℝ) ≤ (s.params i).r := by exact_mod_cast (show 240000 ≤ (s.params i).r by omega)
  refine ⟨X, D, hX, hD, t, ht, fun x y => ?_, ?_⟩
  · refine contrast_weight_bounds ?_ ?_ ?_ ?_ ?_ y
    · exact one_div_nonneg.mpr (by linarith)
    · rw [div_le_one (by linarith)]; linarith
    · linarith [hcs.1]
    · linarith [hcs.2]
    · have hin : univ.map (t.σ x.1) ⊆ initialSegment (s.params i).n b.m := by
        rw [ht.map_σ, ← X.map_φ]; exact map_subset_map.mpr (subset_univ _)
      have hout : univ.map (t.τ x.2) ⊆ (initialSegment (s.params i).n b.m)ᶜ := by
        rw [ht.map_τ, ← X.map_ψ]; exact map_subset_map.mpr (subset_univ _)
      have hC : 0 ≤ C := (abs_nonneg _).trans (hX.bound (t.σ x.1 ⟨0, ?_⟩))
      · refine (node_variance_le (t.σ x.1) (t.τ x.2) _ hin hout (p i).coeff hX.inside hX.outside
          (by linarith : (1:ℝ) ≤ (s.params i).r) hP hC hX.bound hX.energy).trans ?_
        have hK : b.P^2 = K i := Real.sq_sqrt (Nat.cast_nonneg _)
        rw [hK, div_le_iff₀ (lt_of_lt_of_le one_pos hF.K_pos)]
        exact hF.scale_le
      · have h1 : (s.params i).r * b.K ≤ D.Aᶜ.card := ht.scales.2.2.2.2.1
        have h2 : (1:ℝ) ≤ K i := hF.K_pos
        have h3 : 1 ≤ b.K := by exact_mod_cast h2
        exact lt_of_lt_of_le (Nat.mul_pos (by omega) h3) h1
  · obtain ⟨j, hj, hj2, i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, hle⟩ := choose_pair ht hP
      (show 0 < Q by omega) (by omega) ((Nat.le_div_iff_mul_le (show 0 < Q by omega)).mpr hr') hG hη hε
    refine ⟨j, hj, hj2, i₁, h1, i₂, h2, hne, z, hz, hz₁, hz₂, hle.trans (le_of_eq ?_)⟩
    field_simp

end WindowLocal
