module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Joined.DenseBoundary

@[expose] public section

open Finset
open Window

namespace WindowRanks

/-- The reference block at an arbitrary split, with the original cutoff K. -/
def splitBlock {a : Parameters} (b : Split a) : Family a.n :=
  (slice a.n a.d).filter fun X => b.offset X ≤ 0

theorem splitBlock_pure (a : Parameters) (K : ℕ) :
    splitBlock (Split.pure a K) = block a K := by
  unfold splitBlock block
  apply filter_congr
  intro X _
  change (prefixCount (width a K) X : ℤ) - K ≤ 0 ↔ prefixCount (width a K) X ≤ K
  omega

private theorem prefixCount_eq_filter {n : ℕ} (m : ℕ) (X : Row n) :
    prefixCount m X = (X.filter fun y => y.val < m).card := by
  unfold prefixCount
  congr 1
  ext y
  simp [mem_initialSegment]

/-- Moving the cut to the right can only delete rows from the reference block. -/
theorem splitBlock_mono {a : Parameters} {b b' : Split a}
    (hm : b.m ≤ b'.m) (hK : b.K = b'.K) :
    splitBlock b' ⊆ splitBlock b := by
  intro X hX
  obtain ⟨hs, ho⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨hs, ?_⟩
  have hc : prefixCount b.m X ≤ prefixCount b'.m X := by
    rw [prefixCount_eq_filter, prefixCount_eq_filter]
    apply card_le_card
    intro y hy
    obtain ⟨hyX, hylt⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyX, hylt.trans_le hm⟩
  unfold Split.offset at *
  omega

/-- A single moved label deletes exactly the old central rows containing it. -/
theorem splitBlock_succ_sdiff {a : Parameters} (b : Split a) (x : Fin a.n)
    (hx : x.val = b.m) :
    splitBlock b \ splitBlock (⟨b.m + 1, b.K⟩ : Split a) =
      (b.rank 0).filter fun X => x ∈ X := by
  classical
  ext X
  have hfilter : X.filter (fun y : Fin a.n => y.val < b.m + 1) =
      if x ∈ X then insert x (X.filter (fun y : Fin a.n => y.val < b.m))
      else X.filter (fun y : Fin a.n => y.val < b.m) := by
    split_ifs with h
    · ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hy, hy'⟩
        by_cases hlt : y.val < b.m
        · exact Or.inr ⟨hy, hlt⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hy, hy'⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hy, by omega⟩
    · ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy, hy'⟩
        refine ⟨hy, ?_⟩
        by_contra hn
        exact h ((Fin.ext (show y.val = x.val by omega)) ▸ hy)
      · rintro ⟨hy, hy'⟩
        exact ⟨hy, by omega⟩
  have hnot : x ∉ X.filter (fun y : Fin a.n => y.val < b.m) := by simp [hx]
  simp only [splitBlock, Split.rank, mem_filter, mem_sdiff, Split.offset, prefixCount_eq_filter]
  by_cases h : x ∈ X
  · rw [hfilter, ite_eq_left h, card_insert_of_notMem hnot]
    simp only [h, and_true]
    constructor
    · rintro ⟨⟨hs, hc⟩, hn⟩
      refine ⟨hs, ?_⟩
      by_contra hne
      exact hn ⟨hs, by omega⟩
    · rintro ⟨hs, hc⟩
      refine ⟨⟨hs, by omega⟩, ?_⟩
      rintro ⟨_, hn⟩
      omega
  · rw [hfilter, ite_eq_right h]
    simp [h]

private theorem central_link_card_eq {a : Parameters} (b : Split a)
    (x y : Fin a.n) (hx : b.m ≤ x.val) (hy : b.m ≤ y.val) :
    ((b.rank 0).filter (fun X => x ∈ X)).card =
      ((b.rank 0).filter (fun X => y ∈ X)).card := by
  classical
  let e := Equiv.swap x y
  let swapRow (X : Row a.n) := X.map e.toEmbedding
  have hkeep (X : Row a.n) :
      (swapRow X).filter (fun z => z.val < b.m) = X.filter (fun z => z.val < b.m) := by
    ext z
    simp only [swapRow, mem_filter, mem_map_equiv]
    by_cases hz : z.val < b.m
    · have hzx : z ≠ x := fun h => by subst z; omega
      have hzy : z ≠ y := fun h => by subst z; omega
      simp [hz, e, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    · simp [hz]
  have hrank (X : Row a.n) : swapRow X ∈ b.rank 0 ↔ X ∈ b.rank 0 := by
    simp only [Split.rank, mem_filter, mem_slice, Split.offset, prefixCount_eq_filter,
      hkeep, swapRow, card_map]
  have he (X : Row a.n) : swapRow (swapRow X) = X := by
    ext z
    simp [swapRow, e, mem_map_equiv]
  refine card_bij' (fun X _ => swapRow X) (fun X _ => swapRow X) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hr, hx'⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨(hrank X).mpr hr, by simpa [swapRow, e, mem_map_equiv] using hx'⟩
  · intro X hX
    obtain ⟨hr, hy'⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨(hrank X).mpr hr, by simpa [swapRow, e, mem_map_equiv] using hy'⟩
  · exact fun X _ => he X
  · exact fun X _ => he X

/-- The exact factor g/N for the old central rows containing any fixed
outside label, proved by double-counting row-label incidences. -/
theorem central_link_card_mul {a : Parameters} (b : Split a) (hb : b.m ≤ a.n)
    (x : Fin a.n) (hx : b.m ≤ x.val) :
    b.N * ((b.rank 0).filter (fun X => x ∈ X)).card = b.g * (b.rank 0).card := by
  classical
  let O : Row a.n := (initialSegment a.n b.m)ᶜ
  let S := b.rank 0
  have hO : O.card = b.N := by
    simp only [O, card_compl, Fintype.card_fin, card_initialSegment hb, Split.N]
  have hrow (X : Row a.n) (hX : X ∈ S) :
      (O.bipartiteAbove (fun (Y : Row a.n) y => y ∈ Y) X).card = b.g := by
    obtain ⟨hs, hc⟩ := mem_filter.mp hX
    have hin : (X ∩ initialSegment a.n b.m).card = b.K := by
      unfold Split.offset prefixCount at hc
      omega
    have hpartition : O.bipartiteAbove (fun (Y : Row a.n) y => y ∈ Y) X =
        X \ initialSegment a.n b.m := by
      ext y
      simp [Finset.bipartiteAbove, O, and_comm]
    rw [hpartition, card_sdiff, mem_slice.mp hs, inter_comm, hin]
    rfl
  have hlabel (y : Fin a.n) (hy : y ∈ O) :
      (S.bipartiteBelow (fun (Y : Row a.n) z => z ∈ Y) y).card =
        (S.filter (fun X => x ∈ X)).card := by
    have hy' : b.m ≤ y.val := by simpa [O, mem_initialSegment] using hy
    exact central_link_card_eq b y x hy' hx
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := O) (fun (Y : Row a.n) y => y ∈ Y)
  rw [sum_congr rfl hrow, sum_congr rfl hlabel, sum_const, sum_const, hO] at hsum
  simpa [Nat.mul_comm] using hsum.symm

/-- The mass lost when the next label is moved is exactly the old central
atom times the sampling fraction of that label. -/
theorem moved_label_mass {a : Parameters} (b : Split a) (x : Fin a.n)
    (hx : x.val = b.m) :
    ((splitBlock b \ splitBlock (⟨b.m + 1, b.K⟩ : Split a)).card : ℝ) /
      (slice a.n a.d).card = (b.g : ℝ) / b.N * b.W 0 := by
  have hN : (0 : ℝ) < b.N := by
    have h : 0 < b.N := Nat.sub_pos_of_lt (by omega)
    exact_mod_cast h
  have hcard := central_link_card_mul b (by omega) x (by omega)
  have hcount :
      (((b.rank 0).filter (fun X => x ∈ X)).card : ℝ) =
        (b.g : ℝ) * (b.rank 0).card / b.N := by
    apply (eq_div_iff hN.ne').mpr
    rw [mul_comm]
    exact_mod_cast hcard
  rw [splitBlock_succ_sdiff b x hx, hcount, Split.W]
  ring

/-- The size comparison behind (23.1), keeping the exact mass of the rows lost by
moving the split. The estimate on the central atoms is a separate step. -/
theorem shifted_mass_comparison (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card)
    (b : Split a) (hm : width a K ≤ b.m) (hK : K = b.K) :
    b.lowerMissing D 0 + ((block a K \ splitBlock b).card : ℝ) / (slice a.n a.d).card ≤
      b.upper D 0 := by
  classical
  let B := splitBlock b
  have hB : B ⊆ block a K := by
    rw [← splitBlock_pure]
    exact splitBlock_mono hm hK
  have hMissing : b.lowerMissing D 0 = ((B \ D).card : ℝ) / (slice a.n a.d).card := by
    unfold Split.lowerMissing density
    congr 3
    ext X
    simp [B, splitBlock]; tauto
  have hUpper : b.upper D 0 = ((D \ B).card : ℝ) / (slice a.n a.d).card := by
    unfold Split.upper density
    congr 3
    ext X
    simp only [B, splitBlock, mem_sdiff, mem_filter, Nat.cast_zero]
    constructor
    · rintro ⟨hs, hd, ho⟩
      exact ⟨hd, fun h => (not_le_of_gt ho) h.2⟩
    · rintro ⟨hd, ho⟩
      exact ⟨hD hd, hd, lt_of_not_ge fun h => ho ⟨hD hd, h⟩⟩
  have hcap : (B \ D).card + (block a K \ B).card ≤ (D \ B).card := by
    have h₁ := card_sdiff_add_card_eq_card hB
    have h₂ := card_sdiff_add_card_eq_card (inter_subset_left : B ∩ D ⊆ B)
    have h₃ := card_sdiff_add_card_eq_card (inter_subset_right : B ∩ D ⊆ D)
    rw [show B \ (B ∩ D) = B \ D by ext X; simp] at h₂
    rw [show D \ (B ∩ D) = D \ B by ext X; simp] at h₃
    omega
  rw [hMissing, hUpper, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcap) (Nat.cast_nonneg _)

/-- The cardinality lost after moving several labels is the sum of the central
row counts at the successive positions. -/
theorem moved_block_card_add {a : Parameters} (m K b : ℕ) (h : m + b ≤ a.n) :
    (splitBlock (⟨m + b, K⟩ : Split a)).card +
      ∑ i : Fin b,
        (((⟨m + i, K⟩ : Split a).rank 0).filter
          (fun X => ∃ x ∈ X, x.val = m + i)).card =
      (splitBlock (⟨m, K⟩ : Split a)).card := by
  classical
  induction b with
  | zero => simp
  | succ b ih =>
    have hprev : m + b ≤ a.n := by omega
    let x : Fin a.n := ⟨m + b, by omega⟩
    have hloss := splitBlock_succ_sdiff (⟨m + b, K⟩ : Split a) x rfl
    have hsub : splitBlock (⟨m + b + 1, K⟩ : Split a) ⊆
        splitBlock (⟨m + b, K⟩ : Split a) := splitBlock_mono (Nat.le_succ _) rfl
    have hstep := card_sdiff_add_card_eq_card hsub
    rw [hloss] at hstep
    have heq : ∀ X : Row a.n, (∃ y ∈ X, y.val = m + b) ↔ x ∈ X := by
      intro X
      constructor
      · rintro ⟨y, hy, hv⟩
        exact (Fin.ext (show y.val = x.val from hv)) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    simp_rw [heq]
    change (splitBlock (⟨m + b + 1, K⟩ : Split a)).card + (_ + _) = _
    have htotal := ih hprev
    omega

/-- The finite form of (23.1). A uniform lower bound on the central exposure
at each moved label gives the additive gain proportional to the shift. -/
theorem moved_boundary_gain (a : Parameters) (K moved : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card)
    (hwidth : width a K + moved ≤ a.n) (stepMass : ℝ)
    (hstep : ∀ i : Fin moved,
      let v : Split a := ⟨width a K + i, K⟩
      stepMass ≤ (v.g : ℝ) / v.N * v.W 0) :
    let b : Split a := ⟨width a K + moved, K⟩
    b.lowerMissing D 0 + (moved : ℝ) * stepMass ≤ b.upper D 0 := by
  classical
  let b : Split a := ⟨width a K + moved, K⟩
  let S := slice a.n a.d
  let lost (i : Fin moved) :=
    (((⟨width a K + i, K⟩ : Split a).rank 0).filter
      (fun X => ∃ x ∈ X, x.val = width a K + i)).card
  have hcount : (block a K \ splitBlock b).card = ∑ i, lost i := by
    have hsub : splitBlock b ⊆ block a K := by
      rw [← splitBlock_pure]
      exact splitBlock_mono (Nat.le_add_right _ _) rfl
    have htotal := card_sdiff_add_card_eq_card hsub
    have h' := moved_block_card_add (width a K) K moved hwidth
    change _ + _ = (splitBlock (Split.pure a K)).card at h'
    rw [splitBlock_pure a K] at h'
    change (splitBlock b).card + (∑ i, lost i) = (block a K).card at h'
    omega
  have hsingle (i : Fin moved) : stepMass ≤ (lost i : ℝ) / S.card := by
    let v : Split a := ⟨width a K + i, K⟩
    have hlt := i.isLt
    let x : Fin a.n := ⟨width a K + i, by omega⟩
    have he : ∀ X : Row a.n, (∃ y ∈ X, y.val = width a K + i) ↔ x ∈ X := by
      intro X
      constructor
      · rintro ⟨y, hy, hv⟩
        exact (Fin.ext (show y.val = x.val from hv)) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hmul : ((v.rank 0).filter (fun X => x ∈ X)).card = lost i := by
      dsimp only [lost, v]
      simp_rw [he]
    have hmass := moved_label_mass v x rfl
    rw [splitBlock_succ_sdiff v x rfl, hmul] at hmass
    exact (hstep i).trans_eq hmass.symm
  have hsmall : (moved : ℝ) * stepMass ≤
      ((block a K \ splitBlock b).card : ℝ) / S.card := by
    rw [hcount, Nat.cast_sum, sum_div]
    simpa using (sum_le_sum (fun i _ => hsingle i) :
      (∑ _ : Fin moved, stepMass) ≤ ∑ i : Fin moved, (lost i : ℝ) / S.card)
  have hupper := shifted_mass_comparison a K D hD hsize b (Nat.le_add_right _ _) rfl
  change b.lowerMissing D 0 + (moved : ℝ) * stepMass ≤ b.upper D 0
  change (moved : ℝ) * stepMass ≤ ((block a K \ splitBlock b).card : ℝ) /
    (slice a.n a.d).card at hsmall
  linarith

/-- The positive ranks through the number of moved labels must account for
the loss of block mass whenever the later tail is absorbed by the missing
mass. This is the first deduction in §23.1(iii). -/
theorem moved_boundary_band_mass (a : Parameters) (K moved : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card)
    (b : Split a) (hm : width a K ≤ b.m) (hK : K = b.K)
    (htail : b.upper D moved ≤ b.lowerMissing D 0) :
    ((block a K \ splitBlock b).card : ℝ) / (slice a.n a.d).card ≤
      density (slice a.n a.d) (fun X =>
        X ∈ D ∧ 0 < b.offset X ∧ b.offset X ≤ (moved : ℤ)) := by
  classical
  let S := slice a.n a.d
  let later := S.filter fun X => X ∈ D ∧ (moved : ℤ) < b.offset X
  let band := S.filter fun X => X ∈ D ∧ 0 < b.offset X ∧ b.offset X ≤ (moved : ℤ)
  have hd : Disjoint later band := by
    apply disjoint_left.mpr
    intro X hl hb
    exact (not_le_of_gt (mem_filter.mp hl).2.2) (mem_filter.mp hb).2.2.2
  have hUnion : S.filter (fun X => X ∈ D ∧ (0 : ℤ) < b.offset X) = later ∪ band := by
    ext X
    simp only [later, band, mem_filter, mem_union]
    have hmoved : (0 : ℤ) ≤ moved := by positivity
    constructor
    · rintro ⟨hs, ha, hp⟩
      by_cases hl : (moved : ℤ) < b.offset X
      · exact Or.inl ⟨hs, ha, hl⟩
      · exact Or.inr ⟨hs, ha, hp, le_of_not_gt hl⟩
    · rintro (⟨hs, ha, hl⟩ | ⟨hs, ha, hp, _⟩)
      · exact ⟨hs, ha, lt_of_le_of_lt hmoved hl⟩
      · exact ⟨hs, ha, hp⟩
  have hmass : b.upper D 0 =
      b.upper D moved + density S (fun X =>
        X ∈ D ∧ 0 < b.offset X ∧ b.offset X ≤ (moved : ℤ)) := by
    unfold Split.upper density
    rw [Nat.cast_zero]
    change ((S.filter (fun X => X ∈ D ∧ (0 : ℤ) < b.offset X)).card : ℝ) / S.card =
      (later.card : ℝ) / S.card + (band.card : ℝ) / S.card
    rw [hUnion, card_union_of_disjoint hd, Nat.cast_add, add_div]
  have hcapacity := shifted_mass_comparison a K D hD hsize b hm hK
  rw [hmass] at hcapacity
  linarith

example :
    (splitBlock (⟨4, 1⟩ : Split ⟨3, 1, 6, 2⟩) \
      splitBlock (⟨5, 1⟩ : Split ⟨3, 1, 6, 2⟩)).card = 4 := by decide

end WindowRanks
