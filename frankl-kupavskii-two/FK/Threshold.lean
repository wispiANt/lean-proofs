module

public import FK.Basic

open Finset
namespace FK

variable {n k i : ℕ} {S : Finset (Fin n)}

public lemma mem_threshold {X : Finset (Fin n)} :
    X ∈ threshold k i S ↔ X.card = k ∧ i ≤ (X ∩ S).card := by
  simp [threshold]

/-- Extend an i-element seed in S to an edge avoiding D. -/
private lemma extend_seed {R D : Finset (Fin n)} (hR : R ⊆ S) (hr : R.card = i)
    (hRD : Disjoint R D) (hik : i ≤ k) (hd : k + D.card ≤ n) :
    ∃ A ∈ threshold k i S, Disjoint A D := by
  have hsub : R ⊆ univ \ D := fun _ hx =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hRD hx⟩
  have hsize : k ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hRA, hA, hAk⟩ := exists_subsuperset_card_eq hsub (hr.le.trans hik) hsize
  exact ⟨A, mem_threshold.mpr ⟨hAk, hr.ge.trans (card_le_card (subset_inter hRA hR))⟩,
    Disjoint.mono_left hA sdiff_disjoint⟩

private lemma avoid_small (hn : 3 * k ≤ n) (hi : 2 ≤ i) (hik : i ≤ k)
    (hs : S.card = 3 * i - 1) {D : Finset (Fin n)} (hd : D.card ≤ i) :
    ∃ A ∈ threshold k i S, Disjoint A D := by
  have hsize : i ≤ (S \ D).card := le_trans (by omega) (le_card_sdiff D S)
  obtain ⟨R, hR, hr⟩ := exists_subset_card_eq hsize
  exact extend_seed (hR.trans sdiff_subset) hr (Disjoint.mono_left hR sdiff_disjoint)
    hik (by omega)

/-- The threshold examples in (6) have matching number two and no cover of size two. -/
public theorem threshold_admissible (hn : 3 * k ≤ n) (hi : 2 ≤ i) (hik : i ≤ k)
    (hs : S.card = 3 * i - 1) : Admissible k (threshold k i S) := by
  refine ⟨fun _ h => (mem_threshold.mp h).1, ?_, ?_,
    fun _ ht => avoid_small hn hi hik hs (ht.trans hi)⟩
  · rintro ⟨A, ha, B, hb, C, hc, hab, hac, hbc⟩
    have h₁ : Disjoint (A ∩ S) (B ∩ S) :=
      hab.mono inter_subset_left inter_subset_left
    have h₂ : Disjoint ((A ∩ S) ∪ (B ∩ S)) (C ∩ S) :=
      disjoint_union_left.mpr ⟨hac.mono inter_subset_left inter_subset_left,
        hbc.mono inter_subset_left inter_subset_left⟩
    have hsum : (A ∩ S).card + (B ∩ S).card + (C ∩ S).card ≤ S.card := by
      rw [← card_union_of_disjoint h₁, ← card_union_of_disjoint h₂]
      exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
        inter_subset_right)
    rw [mem_threshold] at ha hb hc
    omega
  · obtain ⟨R, hR, hr⟩ := exists_subset_card_eq (show i ≤ S.card by omega)
    obtain ⟨A, ha, har⟩ := avoid_small hn hi hik hs hr.le
    have hA := (mem_threshold.mp ha).1
    obtain ⟨B, hb, hba⟩ := extend_seed hR hr har.symm hik (by omega)
    exact ⟨A, ha, B, hb, hba.symm⟩

end FK
