module

public import FixedProof.Ma.Undo
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Ma, arXiv:2612.29659, proof of (3.3): the inequality `|K| > |H|`. Ma averages over cyclic orders. Here it follows
from the Erdős-Ko-Rado theorem in Mathlib and double counting, which is a different proof of the same inequality. -/
open Finset
namespace Ma
variable {α : Type*} [DecidableEq α]

theorem ekr_sub {N : Finset α} {k : ℕ} {Q : Finset (Finset α)} (hQ : ∀ A ∈ Q, A ⊆ N ∧ A.card = k)
    (hint : ∀ A ∈ Q, ∀ B ∈ Q, (A ∩ B).Nonempty) (h : 2 * k ≤ N.card) : Q.card ≤ (N.card - 1).choose (k - 1) := by
  let e := N.equivFin
  let f : Finset α → Finset (Fin N.card) := fun A => univ.filter fun j => (e.symm j).val ∈ A
  have mf : ∀ A j, j ∈ f A ↔ (e.symm j).val ∈ A := fun A j => by simp [f]
  have hf : ∀ A ⊆ N, (f A).card = A.card := fun A hA => by
    refine card_bij (fun j _ => (e.symm j).val) (fun j hj => (mf A j).mp hj)
      (fun i _ j _ h => e.symm.injective (Subtype.ext h)) (fun a ha => ⟨e ⟨a, hA ha⟩, (mf _ _).mpr (by simpa using ha), by simp⟩)
  have inj : Set.InjOn f (Q : Set (Finset α)) := by
    intro A hA B hB hAB
    have hA := (hQ A hA).1; have hB := (hQ B hB).1
    ext a
    constructor
    · intro ha
      have h1 : e ⟨a, hA ha⟩ ∈ f A := (mf _ _).mpr (by simpa using ha)
      rw [hAB, mf] at h1; simpa using h1
    · intro ha
      have h1 : e ⟨a, hB ha⟩ ∈ f B := (mf _ _).mpr (by simpa using ha)
      rw [← hAB, mf] at h1; simpa using h1
  rw [← card_image_of_injOn inj]
  refine erdos_ko_rado ?_ ?_ (by omega)
  · intro X hX Y hY hd
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hX)
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hY)
    obtain ⟨a, ha⟩ := hint A hA B hB
    obtain ⟨h1, h2⟩ := mem_inter.mp ha
    have hN := (hQ A hA).1 h1
    exact disjoint_left.mp hd ((mf A (e ⟨a, hN⟩)).mpr (by simpa using h1)) ((mf B _).mpr (by simpa using h2))
  · intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hX)
    rw [hf A (hQ A hA).1, (hQ A hA).2]

/-- `(i+1)`-sets with two common points each, in at least `2i+1` points: fewer than a star. -/
theorem two_int {N : Finset α} {i : ℕ} (hi : 1 ≤ i) {Q : Finset (Finset α)} (hQ : ∀ A ∈ Q, A ⊆ N ∧ A.card = i + 1)
    (hint : ∀ A ∈ Q, ∀ B ∈ Q, 2 ≤ (A ∩ B).card) (h : 2 * i + 1 ≤ N.card) : Q.card < (N.card - 1).choose i := by
  rcases h.eq_or_lt with h | h
  · have inj : Set.InjOn (fun A => N \ A) (Q : Set (Finset α)) := by
      intro A hA B hB hAB
      have hAB : N \ A = N \ B := hAB
      rw [← Finset.sdiff_sdiff_eq_self (hQ A hA).1, hAB, Finset.sdiff_sdiff_eq_self (hQ B hB).1]
    have h1 := ekr_sub (N := N) (k := i) (Q := Q.image fun A => N \ A) (by
      intro X hX
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have := hQ A hA
      exact ⟨sdiff_subset, by rw [card_sdiff_of_subset this.1]; omega⟩) (by
      intro X hX Y hY
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      have a1 := hQ A hA; have a2 := hQ B hB
      rw [← sdiff_union_distrib, ← card_pos, card_sdiff_of_subset (union_subset a1.1 a2.1)]
      have := card_union_add_card_inter A B; have := hint A hA B hB
      omega) (by omega)
    rw [card_image_of_injOn inj] at h1
    refine h1.trans_lt ?_
    rw [← h, show 2 * i + 1 - 1 = 2 * i by omega]
    have h2 := Nat.choose_succ_right_eq (2 * i) (i - 1)
    rw [show i - 1 + 1 = i by omega, show 2 * i - (i - 1) = i + 1 by omega] at h2
    have h3 : 0 < (2 * i).choose (i - 1) := Nat.choose_pos (by omega)
    by_contra h4
    have := Nat.mul_le_mul_right i (not_lt.mp h4)
    nlinarith
  · have pos : 0 < (N.card - 1).choose i := Nat.choose_pos (by omega)
    rcases Q.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · simpa using pos
    have g1 := hQ g hg
    have ex : ∃ A ∈ Q, ∃ B ⊆ N, B.card = i + 1 ∧ (A ∪ B).card ≤ i + 1 + 1 ∧ B ∉ Q := by
      by_contra hn
      push Not at hn
      obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (show i + 1 ≤ (N \ g).card by rw [card_sdiff_of_subset g1.1]; omega)
      have h2 := walk (W := N) (k := i + 1) (p := fun A => A ∈ Q) (fun S _ S' hS' _ c2 c3 h => hn S h S' hS' c2 c3) _
        g g1.1 B (hB.trans sdiff_subset) g1.2 cB rfl hg
      have h3 := hint g hg B h2
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_right hB)] at h3
      simp at h3
    obtain ⟨A, hA, B, hB, cB, hAB, hBQ⟩ := ex
    have near : ∀ C ∈ Q, (C ∩ B).Nonempty := by
      intro C hC
      rw [← card_pos]
      have h1 := hint C hC A hA
      have h2 := card_union_add_card_inter A B
      have h3 : (C ∩ A) ∩ B ⊆ C ∩ B := inter_subset_inter_right inter_subset_left
      have h4 : (A \ B).card ≤ 1 := by have := card_sdiff_add_card_inter A B; have := (hQ A hA).2; omega
      have h5 : ((C ∩ A) \ B).card ≤ 1 := (card_le_card (sdiff_subset_sdiff inter_subset_right subset_rfl)).trans h4
      have h6 := card_sdiff_add_card_inter (C ∩ A) B
      have := card_le_card h3
      omega
    have h1 := ekr_sub (N := N) (k := i + 1) (Q := insert B Q) (by
      intro X hX
      rcases mem_insert.mp hX with rfl | hX
      · exact ⟨hB, cB⟩
      · exact hQ X hX) (by
      intro X hX Y hY
      rcases mem_insert.mp hX with h1 | h1 <;> rcases mem_insert.mp hY with h2 | h2
      · rw [h1, h2, inter_self, ← card_pos]; omega
      · rw [h1, inter_comm]; exact near Y h2
      · rw [h2]; exact near X h1
      · rw [← card_pos]; have := hint X h1 Y h2; omega) (by omega)
    rw [card_insert_of_notMem hBQ] at h1
    simpa using h1

/-- Ma: `|K| > |H|`. -/
theorem shadow_lt {M : Finset α} {i : ℕ} {H : Finset (Finset α)} (hH : ∀ A ∈ H, A ⊆ M ∧ A.card = i + 1)
    (hint : ∀ A ∈ H, ∀ B ∈ H, 2 ≤ (A ∩ B).card) (hM : 3 * i + 1 ≤ M.card) (hne : H.Nonempty) :
    H.card < ((M.powersetCard i).filter fun E => ∃ A ∈ H, Disjoint A E).card := by
  obtain ⟨g, hg⟩ := hne
  have hi : 1 ≤ i := by have := hint g hg g hg; rw [inter_self, (hH g hg).2] at this; omega
  set K := (M.powersetCard i).filter fun E => ∃ A ∈ H, Disjoint A E with hK
  have up : ∀ A ∈ H, (M.card - i - 1).choose i ≤ (K.filter fun E => Disjoint A E).card := by
    intro A hA
    have h1 := hH A hA
    rw [show M.card - i - 1 = (M \ A).card by rw [card_sdiff_of_subset h1.1]; omega, ← card_powersetCard]
    refine card_le_card fun E hE => ?_
    obtain ⟨h2, h3⟩ := mem_powersetCard.mp hE
    have hd : Disjoint A E := disjoint_sdiff.mono_right h2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h2.trans sdiff_subset, h3⟩, A, hA, hd⟩, hd⟩
  have down : ∀ E ∈ K, (H.filter fun A => Disjoint A E).card < (M.card - i - 1).choose i := by
    intro E hE
    obtain ⟨h1, -⟩ := mem_filter.mp hE
    obtain ⟨h2, h3⟩ := mem_powersetCard.mp h1
    have h4 : (M \ E).card = M.card - i := by rw [card_sdiff_of_subset h2, h3]
    have := two_int (N := M \ E) hi (Q := H.filter fun A => Disjoint A E) (fun A hA => by
      obtain ⟨h5, h6⟩ := mem_filter.mp hA
      exact ⟨subset_sdiff.mpr ⟨(hH A h5).1, h6⟩, (hH A h5).2⟩)
      (fun A hA B hB => hint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1) (by omega)
    rwa [h4] at this
  have pos : 0 < (M.card - i - 1).choose i := Nat.choose_pos (by omega)
  have hKne : K.Nonempty := by
    obtain ⟨E, hE⟩ := card_pos.mp (pos.trans_le (up g hg)); exact ⟨E, (mem_filter.mp hE).1⟩
  have dc : ∑ A ∈ H, (K.filter fun E => Disjoint A E).card = ∑ E ∈ K, (H.filter fun A => Disjoint A E).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun A E => Disjoint A E)
  have h1 : H.card * (M.card - i - 1).choose i ≤ ∑ A ∈ H, (K.filter fun E => Disjoint A E).card := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ up
  have h2 : ∑ E ∈ K, (H.filter fun A => Disjoint A E).card < K.card * (M.card - i - 1).choose i := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty hKne down
  exact lt_of_mul_lt_mul_right ((h1.trans_eq dc).trans_lt h2) (Nat.zero_le _)
end Ma
