module

public import Mathlib.Data.Finset.Max
public import Joined.Window.Statements

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Window

theorem mem_slice {n d : ℕ} {X : Row n} : X ∈ slice n d ↔ X.card = d := by
  simp [slice]

theorem mem_initialSegment {n v : ℕ} {x : Fin n} :
    x ∈ initialSegment n v ↔ x.val < v := by
  simp [initialSegment]

theorem card_initialSegment {n v : ℕ} (h : v ≤ n) :
    (initialSegment n v).card = v := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => mem_initialSegment)).trans
    (Fintype.card_fin_lt_of_le h)

theorem card_rightShift {n : ℕ} {X : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) : (rightShift X x y).card = X.card := by
  rw [rightShift, card_insert_of_notMem (fun h => hy (mem_erase.mp h).2),
    card_erase_add_one hx]

theorem prefixCount_rightShift_le {n v : ℕ} {X : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) (hxy : x < y) :
    prefixCount v (rightShift X x y) ≤ prefixCount v X := by
  let I := initialSegment n v
  change ((rightShift X x y) ∩ I).card ≤ (X ∩ I).card
  by_cases hyI : y ∈ I
  · have hxI : x ∈ I := mem_initialSegment.mpr (lt_trans hxy (mem_initialSegment.mp hyI))
    have hEq : rightShift X x y ∩ I = rightShift (X ∩ I) x y := by
      ext z
      by_cases hz : z = y
      · subst z
        simp [rightShift, hyI]
      · simp [rightShift, hz, and_assoc]
    rw [hEq, card_rightShift (mem_inter.mpr ⟨hx, hxI⟩)
      (fun h => hy (mem_inter.mp h).1)]
  · apply card_le_card
    intro z hz
    obtain ⟨hz', hzI⟩ := mem_inter.mp hz
    rcases mem_insert.mp hz' with heq | hremoved
    · subst z
      exact (hyI hzI).elim
    · exact mem_inter.mpr ⟨(mem_erase.mp hremoved).2, hzI⟩

theorem mem_block {a : Parameters} {K : ℕ} {X : Row a.n} :
    X ∈ block a K ↔ X.card = a.d ∧ prefixCount (width a K) X ≤ K := by
  simp [block, mem_slice]

/-- A witness prefix whose total multiplicity is at most its length minus `t`. -/
theorem uncovered_of_prefix_sum (a : Parameters) {m : ℕ} (hm : m ≤ a.n)
    (X : Fin a.r → Row a.n)
    (h : a.t + (∑ i, prefixCount m (X i)) ≤ m) :
    a.t ≤ (univ.filter fun x => ∀ i, x ∉ X i).card := by
  let I := initialSegment a.n m
  let covered := univ.biUnion fun i => X i ∩ I
  have hsub : covered ⊆ I := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hi).2
  have hcount : covered.card ≤ ∑ i, prefixCount m (X i) := card_biUnion_le
  have hout : I \ covered ⊆ univ.filter fun x => ∀ i, x ∉ X i := by
    intro x hx
    obtain ⟨hxI, hn⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hxi
    exact hn (mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hxi, hxI⟩⟩)
  have hcard := card_sdiff_add_card_eq_card hsub
  change (I \ covered).card + covered.card = I.card at hcard
  rw [show I.card = m from card_initialSegment hm] at hcard
  exact (by omega : a.t ≤ (I \ covered).card).trans (card_le_card hout)

theorem block_admissible (a : Parameters) (K : ℕ) (hm : width a K ≤ a.n) :
    Shifted (block a K) ∧ Admissible a (block a K) := by
  constructor
  · intro X x y hX hx hy hxy
    obtain ⟨hd, hK⟩ := mem_block.mp hX
    exact mem_block.mpr ⟨(card_rightShift hx hy).trans hd,
      (prefixCount_rightShift_le hx hy hxy).trans hK⟩
  · refine ⟨fun X hX => (mem_block.mp hX).1, ?_⟩
    intro X hX
    apply uncovered_of_prefix_sum a hm X
    have hsum : (∑ i, prefixCount (width a K) (X i)) ≤ ∑ _ : Fin a.r, K :=
      sum_le_sum fun i _ => (mem_block.mp (hX i)).2
    simpa [width] using Nat.add_le_add_left hsum a.t

theorem slice_expectation : Stmt_0_3 := by
  unfold Stmt_0_3
  intros
  rfl

theorem relative_distance : Stmt_1_4 := by
  intro s K
  simp [RelClose, LittleO]

theorem exists_shiftedMaximum (a : Parameters) {D : Family a.n}
    (hD : Shifted D) (hA : Admissible a D) :
    ∃ E : Family a.n, ShiftedMaximum a E ∧ D.card ≤ E.card := by
  classical
  let S : Finset (Family a.n) := univ.filter fun E => Shifted E ∧ Admissible a E
  have hDS : D ∈ S := mem_filter.mpr ⟨mem_univ _, hD, hA⟩
  obtain ⟨E, hES, hmax⟩ := exists_max_image S card ⟨D, hDS⟩
  obtain ⟨heS, heA⟩ := (mem_filter.mp hES).2
  exact ⟨E, ⟨heS, heA, fun F hF hFA => hmax F (mem_filter.mpr ⟨mem_univ _, hF, hFA⟩)⟩,
    hmax D hDS⟩

theorem maximal_reduction
    (h : ∀ s : Sequence, s.Base → s.Maximum → s.EventuallyBlock) :
    ∀ s : Sequence, s.Base → s.EventuallyBlock := by
  classical
  intro s hs
  choose E hE hcard using fun i =>
    exists_shiftedMaximum (s.params i) (hs.1 i).2.2.2.2.1 (hs.1 i).2.2.2.2.2.1
  let sE : Sequence := ⟨s.params, E⟩
  have hBaseE : sE.Base := by
    refine ⟨fun i => ?_, hs.2⟩
    obtain ⟨hv, hr, hu, hn, _, _, hdom⟩ := hs.1 i
    exact ⟨hv, hr, hu, hn, (hE i).1, (hE i).2.1, fun K hK => (hdom K hK).trans (hcard i)⟩
  have hBlocksE := h sE hBaseE hE
  have hMaxS : ∀ᶠ i in atTop, ShiftedMaximum (s.params i) (s.family i) := by
    filter_upwards [hBlocksE] with i hi
    obtain ⟨K, hK, he⟩ := hi
    change E i = _ at he
    obtain ⟨_, _, _, _, hS, hA, hdom⟩ := hs.1 i
    have hcard' : (E i).card ≤ (s.family i).card := he ▸ hdom K hK
    exact ⟨hS, hA, fun F hF hFA => ((hE i).2.2 F hF hFA).trans hcard'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hMaxS
  let tail := s.subseq (fun i => i + N)
  have hT : Tendsto (fun i : ℕ => i + N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have hb : tail.Base :=
    ⟨fun i => hs.1 (i + N), hs.2.1.comp hT, hs.2.2.comp hT⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h tail hb (fun i => hN (i + N) (by omega)))
  refine eventually_atTop.2 ⟨M + N, fun i hi => ?_⟩
  have hh := hM (i - N) (by omega)
  change IsBlock (s.params (i - N + N)) (s.family (i - N + N)) at hh
  rwa [Nat.sub_add_cancel (by omega : N ≤ i)] at hh

end Window
