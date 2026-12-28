module

public import Joined.Window.RankCentral
public import Joined.Window.WidthBand

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

/-- Sum misses across a fixed strip around zero, a middle range with a
conditional crossing estimate, and the negative tail. -/
theorem block_miss_bound {a : Parameters} (K : ℕ)
    (p : Row a.n → Prop) [DecidablePred p] {R T C L τ : ℝ}
    (hR : 0 ≤ R) (hτ : 0 ≤ τ)
    (hSlice : 0 < (slice a.n a.d).card)
    (hNear : ∀ j : ℤ, -(j : ℝ) ≤ R → j ≤ 0 →
      (Split.pure a K).W j ≤ C * (Split.pure a K).W 0)
    (hMid : ∀ j : ℤ, R < -(j : ℝ) → -(j : ℝ) ≤ T →
      ((((Split.pure a K).rank j).filter p).card : ℝ) ≤
        τ * ((Split.pure a K).rank j).card)
    (hTail : density (slice a.n a.d) (fun X => ((Split.pure a K).offset X : ℝ) < -T) ≤ L) :
    (((block a K).filter p).card : ℝ) / (slice a.n a.d).card ≤
      (R + 1) * (C * (Split.pure a K).W 0) +
        τ * ((block a K).card / (slice a.n a.d).card : ℝ) + L := by
  classical
  let b := Split.pure a K
  let S := slice a.n a.d
  let J := Icc (-(K : ℤ)) 0
  let near := J.filter (fun (j : ℤ) => -(j : ℝ) ≤ R)
  let middle := J.filter (fun (j : ℤ) => R < -(j : ℝ) ∧ -(j : ℝ) ≤ T)
  let tail := J.filter (fun (j : ℤ) => T < -(j : ℝ))
  let U : ℝ := C * b.W 0 * S.card
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hSlice
  have hCover : J ⊆ near ∪ middle ∪ tail := by
    intro j hj
    by_cases hn : -(j : ℝ) ≤ R
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj, hn⟩))
    by_cases hm : -(j : ℝ) ≤ T
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj, lt_of_not_ge hn, hm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hj, lt_of_not_ge hm⟩)
  have hBound (j : ℤ) (hj : j ∈ near) : ((b.rank j).card : ℝ) ≤ U := by
    obtain ⟨hj, hr⟩ := mem_filter.mp hj
    exact (div_le_iff₀ hS).mp (hNear j hr (mem_Icc.mp hj).2)
  have hFinite := block_filter_card_le_of_band_bounds a K p near middle tail
    hCover (filter_subset _ _) hτ hBound (fun j hj =>
      hMid j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2)
  have hCardNat : near.card ≤ (⌊R⌋₊ + 1) := by
    let n := ⌊R⌋₊
    have hSub : near ⊆ Icc (-(n : ℤ)) 0 := by
      intro j hj
      obtain ⟨hj, hnear⟩ := mem_filter.mp hj
      have hj₀ := (mem_Icc.mp hj).2
      have hcast : ((-j).toNat : ℝ) = -(j : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hj₀), Int.cast_neg]
      have hFloor : (-j).toNat ≤ n := Nat.le_floor ((le_of_eq hcast).trans hnear)
      apply mem_Icc.mpr
      exact ⟨by omega, hj₀⟩
    refine (card_le_card hSub).trans_eq ?_
    rw [Int.card_Icc]
    omega
  have hCard : (near.card : ℝ) ≤ R + 1 := by
    have hN : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    exact (by exact_mod_cast hCardNat : (near.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1).trans
      (add_le_add_left hN _)
  have hU : 0 ≤ U := (Nat.cast_nonneg (α := ℝ) ((b.rank 0).card)).trans
    (hBound 0 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hR⟩))
  have hTailCard : (∑ j ∈ tail, ((b.rank j).card : ℝ)) ≤ L * S.card := by
    have hEq : (∑ j ∈ tail, (b.rank j).card) =
        (S.filter (fun X => b.offset X ∈ tail)).card := by
      exact sum_card_fiberwise_eq_card_filter S tail b.offset
    have hSub : S.filter (fun X => b.offset X ∈ tail) ⊆
        S.filter (fun X => (b.offset X : ℝ) < -T) := by
      intro X hX
      obtain ⟨hXS, hXT⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hXS, by linarith only [(mem_filter.mp hXT).2]⟩
    have hCards := card_le_card hSub
    have hCount : (∑ j ∈ tail, ((b.rank j).card : ℝ)) ≤
        ((S.filter (fun X => (b.offset X : ℝ) < -T)).card : ℝ) := by
      exact_mod_cast hEq.trans_le hCards
    exact hCount.trans ((div_le_iff₀ hS).mp hTail)
  have hTotal := hFinite.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hCard hU) (le_refl _)) hTailCard)
  apply (div_le_iff₀ hS).mpr
  change _ ≤ ((R + 1) * (C * b.W 0) + τ * ((block a K).card / S.card : ℝ) + L) * S.card
  convert hTotal using 1
  dsimp [U]
  field_simp [hS.ne']

/-- A uniform crossing estimate on the middle ranks implies a vanishing
fraction of misses. The strip and the tail are paid for using §21.1. -/
theorem block_misses_littleO_of_middle_band {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : s.Base) (hP : PureWidths s K) (hA : AssumptionA s K c₁)
    (p : (i : ℕ) → Row (s.params i).n → Prop) [∀ i, DecidablePred (p i)]
    (hMid : ∀ A η τ : ℝ, 0 < A → 0 < η → 0 < τ →
      ∀ᶠ i in atTop, ∀ j : ℤ,
        let b := Split.pure (s.params i) (K i)
        η / b.H < -(j : ℝ) → -(j : ℝ) ≤ A / b.H →
        (((b.rank j).filter (p i)).card : ℝ) ≤ τ * (b.rank j).card) :
    LittleO (fun i => ((block (s.params i) (K i)).filter (p i)).card)
      (fun i => (block (s.params i) (K i)).card) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let S i := slice (a i).n (a i).d
  let B i := ((block (a i) (K i)).card : ℝ) / (S i).card
  obtain ⟨_, _, _, _, hRank⟩ := rank_ratios.2.2 c₁ hc₁
  obtain ⟨_, _, ⟨_, D, hD, hMass⟩, hAtoms, hTails⟩ := hRank s K hs hP hA
  obtain ⟨_, C, _, hC, hStrip⟩ := hAtoms 1 one_pos
  obtain ⟨hHT, hScale⟩ := central_scale hs hP hA
  intro ε hε
  let η := min 1 (ε / (6 * C * D))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηcost : 2 * η * C * D ≤ ε / 3 := by
    have hDen : 0 < 6 * C * D := by positivity
    have h := (le_div_iff₀ hDen).mp (min_le_right (1 : ℝ) (ε / (6 * C * D)))
    linarith only [show 6 * η * C * D ≤ ε by simpa only [η, mul_assoc, mul_comm, mul_left_comm] using h]
  obtain ⟨A, hApos, hTail⟩ := hTails (ε / (3 * D)) (by positivity)
  filter_upwards [hHT.eventually (gt_mem_nhds hη), hScale, hMass, hStrip, hTail,
    hMid A η (ε / 3) hApos hη (by positivity)] with i hSmall hScale hMass hStrip hTail hMid
  have hH := hScale.1
  have hW := hScale.2.2.2.1
  have hS : 0 < (S i).card := by
    by_contra! h
    have hz : (S i).card = 0 := Nat.eq_zero_of_le_zero h
    have hz' : (b i).W 0 = 0 := by unfold Split.W; change _ / ((S i).card : ℝ) = _; simp [hz]
    rw [hz'] at hW
    exact (lt_irrefl _ hW).elim
  have hSr : (0 : ℝ) < (S i).card := by exact_mod_cast hS
  have hB : 0 ≤ B i := by dsimp [B]; positivity
  have hRatio : (b i).W 0 / (b i).H ≤ D * B i := by
    change |(b i).W 0 / (b i).H| ≤ D * |B i| at hMass
    rwa [abs_of_nonneg (div_nonneg hW.le hH.le), abs_of_nonneg hB] at hMass
  have hNear (j : ℤ) (hj : -(j : ℝ) ≤ η / (b i).H) (hneg : j ≤ 0) :
      (b i).W j ≤ C * (b i).W 0 := by
    have hneg' : (j : ℝ) ≤ 0 := by exact_mod_cast hneg
    have habs : |(j : ℝ)| ≤ 1 / (b i).H := by
      rw [abs_of_nonpos hneg']
      exact hj.trans (div_le_div_of_nonneg_right hη₁ hH.le)
    exact (hStrip j habs).2
  have hTail' : density (S i) (fun X => ((b i).offset X : ℝ) < -(A / (b i).H)) ≤
      (ε / 3) * B i := by
    rw [mul_div_assoc, neg_div] at hTail
    refine hTail.trans ((mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ ε / (3 * D))).trans_eq ?_)
    field_simp
  have hBand := block_miss_bound (K i) (p i) (div_nonneg hη.le hH.le)
    (show 0 ≤ ε / 3 by positivity) hS hNear hMid hTail'
  have hNear' : (η / (b i).H + 1) * (C * (b i).W 0) ≤ (ε / 3) * B i := by
    have he : 1 ≤ η / (b i).H := (le_div_iff₀ hH).mpr (by simpa using hSmall.le)
    calc
      _ ≤ (2 * (η / (b i).H)) * (C * (b i).W 0) :=
        mul_le_mul_of_nonneg_right (by linarith only [he]) (mul_nonneg hC.le hW.le)
      _ = (2 * η * C) * ((b i).W 0 / (b i).H) := by ring
      _ ≤ (2 * η * C) * (D * B i) := mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = (2 * η * C * D) * B i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηcost hB
  have hFinal : (((block (a i) (K i)).filter (p i)).card : ℝ) / (S i).card ≤ ε * B i :=
    hBand.trans (by linarith only [hNear'])
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  change _ ≤ ε * ((block (a i) (K i)).card : ℝ)
  exact ((div_le_iff₀ hSr).mp hFinal).trans_eq (by
    dsimp [B]
    field_simp)

end Window
