module

public import Joined.CompleteCentralTargets
public import Joined.MovedSliceTV
public import Joined.ProtectedComplementSelection
public import Joined.ProtectedTargetRows

@[expose] public section

open Finset Window

namespace WindowRanks

/-- In rank coordinates, the density of the protected outside link is
exactly the acceptance density of its tagged complement draw. -/
theorem complement_tagged_right_density {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (k l : ℕ) (y : Fin b.N) (p : Bool) :
    let x := (rankPairOutside b hm y).val
    let S := (complementInside b hm Z).powersetCard k ×ˢ (complementOutside b hm Z).powersetCard l
    let T := (productSlice b.m b.N k l).filter (PartDisjoint Z)
    density (S.filter (fun X => x ∈ X.2 ↔ p = true)) (· ∉ complementAccepted b hm Z D k l) =
      density (T.filter (fun X => y ∈ X.2 ↔ p = true)) (· ∉ acceptedRankPairs b hm D k l) := by
  classical
  intro x S T
  let E := complementPairEmbedding b hm
  have hs : T.map E = S := complement_product_map b hm Z k l
  have he (X : RowPair b.m b.N) : x ∈ (E X).2 ↔ y ∈ X.2 := by
    change ((rankPairOutside b hm).trans Fin.valEmbedding y) ∈
      X.2.map ((rankPairOutside b hm).trans Fin.valEmbedding) ↔ y ∈ X.2
    exact mem_map' _
  have hpass (X : RowPair b.m b.N) (hX : X ∈ T) :
      E X ∈ complementAccepted b hm Z D k l ↔ X ∈ acceptedRankPairs b hm D k l := by
    have hX' := mem_map_of_mem E hX
    rw [hs] at hX'
    change E X ∈ (complementInside b hm Z).powersetCard k ×ˢ
      (complementOutside b hm Z).powersetCard l at hX'
    have hX'' := (mem_filter.mp hX).1
    simp only [acceptedRankPairs,complementAccepted,mem_filter,hX',hX'',true_and]
    rw [complementPairRow b hm]
  rw [← hs,filter_map]
  have hg : T.filter (((fun X : Finset ℕ × Finset ℕ => x ∈ X.2 ↔ p = true)) ∘ E) =
      T.filter (fun X => y ∈ X.2 ↔ p = true) := by
    apply filter_congr
    intro X _
    simp only [Function.comp_apply,he]
  rw [hg]
  unfold density
  rw [filter_map,card_map,card_map]
  have hf : (T.filter (fun X => y ∈ X.2 ↔ p = true)).filter
      (((· ∉ complementAccepted b hm Z D k l)) ∘ E) =
      (T.filter (fun X => y ∈ X.2 ↔ p = true)).filter
        (· ∉ acceptedRankPairs b hm D k l) := by
    apply filter_congr
    intro X hX
    exact not_congr (hpass X (mem_filter.mp hX).1)
  rw [hf]

/-- Removing the least outside label cannot reduce the density of a
shifted test. This relative estimate applies even at exponentially
small acceptance probabilities. -/
theorem shifted_avoid_least_outside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (Z : RowPair b.m b.N) (D : Family a.n) (hD : Shifted D) (k l y : ℕ) :
    let V := complementInside b hm Z
    let U := complementOutside b hm Z
    let E := complementAccepted b hm Z D k l
    let S := V.powersetCard k ×ˢ U.powersetCard l
    (∀ z ∈ U, y ≤ z) → l ≤ (U.erase y).card →
    density S (· ∈ E) ≤ density (S.filter (fun X => y ∉ X.2)) (· ∈ E) := by
  classical
  intro V U E S hmin hl
  have hA : (S.filter (fun X => y ∉ X.2)) = V.powersetCard k ×ˢ (U.erase y).powersetCard l := by
    ext X
    simp only [S, mem_filter, mem_product, mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩
      exact ⟨ha,fun x hx => mem_erase.mpr ⟨fun h => hd (h ▸ hx),hb hx⟩,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨ha,hb.trans (erase_subset _ _),hc⟩,fun hy => (notMem_erase _ _) (hb hy)⟩
  rw [show S = V.powersetCard k ×ˢ U.powersetCard l by rfl, hA]
  rw [product_slice_passing_density,product_slice_passing_density]
  let F (X Y : Finset ℕ) : ℝ := if (X,Y) ∈ E then 1 else 0
  change sliceAvg V k (fun X => sliceAvg U l (F X)) ≤
    sliceAvg V k (fun X => sliceAvg (U.erase y) l (F X))
  apply avg_mono
  intro X _ _
  refine remove_initial_segment_increases_average U (U.erase y) (erase_subset _ _) ?_ l hl (F X) ?_
  · intro x hx z hz
    have hxy : x = y := by
      by_contra he
      exact (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨he,(mem_sdiff.mp hx).1⟩)
    subst x
    exact lt_of_le_of_ne (hmin z (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm
  · intro Y hY x hx z hz hzY hxz
    by_cases H : (X,Y) ∈ E
    · simp [F,H,show (X,insert z (Y.erase x)) ∈ E from
        complement_right_shift b hm Z D hD k l X Y H x hx z hz hzY hxz]
    · simp only [F,H,ite_false]
      split_ifs <;> norm_num

/-- Restoring a protected label changes any completion test density by
at most that label's exact inclusion fraction. -/
theorem restore_protected_right_density (V U : Finset ℕ) (k l y : ℕ)
    (hy : y ∈ U) (hk : k ≤ V.card) (hl : l ≤ (U.erase y).card)
    (p : Finset ℕ × Finset ℕ → Prop) [DecidablePred p] :
    let S := V.powersetCard k ×ˢ U.powersetCard l
    |density S p - density (S.filter (fun X => y ∉ X.2)) p| ≤ (l : ℝ)/U.card := by
  classical
  intro S
  let T := S.filter (fun X => y ∉ X.2)
  have hT : T = V.powersetCard k ×ˢ (U.erase y).powersetCard l := by
    ext X
    simp only [T,S,mem_filter,mem_product,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩
      exact ⟨ha,fun x hx => mem_erase.mpr ⟨fun h => hd (h ▸ hx),hb hx⟩,hc⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨ha,hb.trans (erase_subset _ _),hc⟩,fun hy => (notMem_erase _ _) (hb hy)⟩
  have hT₀ : T.Nonempty := by
    rw [hT]
    exact (powersetCard_nonempty.mpr hk).product (powersetCard_nonempty.mpr hl)
  have h := density_subset_error S T (filter_subset _ _) hT₀ p
  refine h.trans_eq ?_
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
  have hv : (0 : ℝ) < V.card.choose k := choose_pos' hk
  have hlU := hl.trans (card_erase_le (a := y) (s := U))
  have hw : (0 : ℝ) < U.card.choose l := choose_pos' hlU
  have hu' : (U.erase y).card+1 = U.card := card_erase_add_one hy
  have hchoose := Nat.choose_mul_succ_eq (U.erase y).card l
  rw [hu'] at hchoose
  have hchoose' :
      ((U.erase y).card.choose l : ℝ)*U.card = (U.card.choose l : ℝ) * ((U.card : ℝ)-l) := by
    have hc := congrArg (fun z : ℕ => (z : ℝ)) hchoose
    simpa only [Nat.cast_mul,Nat.cast_sub hlU] using hc
  rw [hT]
  dsimp [S]
  simp only [card_product,card_powersetCard,Nat.cast_mul]
  field_simp [hu.ne',hv.ne',hw.ne']
  linear_combination -hchoose'

end WindowRanks
