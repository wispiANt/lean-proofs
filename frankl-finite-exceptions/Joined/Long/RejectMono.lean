module

public import Joined.Last.Avg
public import Joined.Window.RankExpansion

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowLong

private theorem same_rank_slice {a : Parameters} (b : Split a) {j : ℤ} {A : Row a.n}
    (hA : A ∈ b.rank j) : Last.slice a.n b.m a.d (prefixCount b.m A) = b.rank j := by
  have hj := (mem_filter.mp hA).2
  ext X
  rw [Last.mem_slice, Split.rank, mem_filter, Window.mem_slice]
  have h (Z : Row a.n) : (Z ∩ Last.inside a.n b.m).card = prefixCount b.m Z := rfl
  rw [h]
  exact and_congr_right (fun _ => by
    unfold Split.offset at hj ⊢
    omega)

private theorem avg_rank_acceptance {a : Parameters} (b : Split a) (D : Family a.n)
    {j : ℤ} {A : Row a.n} (hA : A ∈ b.rank j) :
    Last.avg a.n b.m (fun σ => familyTest D (σ • A)) = b.p D j := by
  have ha : A ∈ Last.slice a.n b.m a.d (prefixCount b.m A) := by
    rw [same_rank_slice b hA]
    exact hA
  rw [Last.avg_slice ha, same_rank_slice b hA, Split.p, expect_eq_sum_div_card]
  simp only [familyTest]
  rw [sum_boole]
  rw [show (b.rank j).filter (fun X => X ∈ D) = b.rank j ∩ D by ext X; simp]

private theorem avg_rank_rejection {a : Parameters} (b : Split a) (D : Family a.n)
    {l : ℕ} {A : Row a.n} (hA : A ∈ b.rank (-(l : ℤ))) :
    Last.avg a.n b.m (fun σ => familyTest (Window.slice a.n a.d \ D) (σ • A)) =
      b.reject D l := by
  have ha : A ∈ Last.slice a.n b.m a.d (prefixCount b.m A) := by
    rw [same_rank_slice b hA]
    exact hA
  rw [Last.avg_slice ha, same_rank_slice b hA, Split.reject, expect_eq_sum_div_card]
  simp only [familyTest]
  rw [sum_boole]
  rw [show (b.rank (-(l : ℤ))).filter (fun X => X ∈ Window.slice a.n a.d \ D) =
      b.rank (-(l : ℤ)) \ D by
    ext X
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_filter.mp h.1).1, h.2⟩⟩]

/-- One further negative offset reduces the rejection fraction. The
coupling reverses one inside-to-outside shift in every permutation. -/
theorem reject_succ_le_of_nonempty_rank {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : b.m ≤ a.n) (hK : b.K ≤ b.m)
    (hg : 0 < b.g) (l : ℕ) (B : Row a.n) (hB : B ∈ b.rank (-((l + 1 : ℕ) : ℤ))) :
    b.reject D (l + 1) ≤ b.reject D l := by
  classical
  let I := initialSegment a.n b.m
  have hBI : (B ∩ I).card + (l + 1) = b.K := by
    have h := (mem_filter.mp hB).2
    change ((B ∩ I).card : ℤ) - b.K = -((l + 1 : ℕ) : ℤ) at h
    omega
  have hBcard := mem_slice.mp (mem_filter.mp hB).1
  have hI : I.card = b.m := Window.card_initialSegment hm
  obtain ⟨x, hxI, hxB⟩ : ∃ x, x ∈ I ∧ x ∉ B := by
    by_contra hn
    have hs : I ⊆ B ∩ I := by
      intro x hx
      exact mem_inter.mpr ⟨by by_contra hh; exact hn ⟨x, hx, hh⟩, hx⟩
    have hc := card_le_card hs
    omega
  obtain ⟨y, hyB, hyI⟩ : ∃ y, y ∈ B ∧ y ∉ I := by
    by_contra hn
    have hs : B ⊆ B ∩ I := by
      intro y hy
      exact mem_inter.mpr ⟨hy, by by_contra hh; exact hn ⟨y, hy, hh⟩⟩
    have hc := card_le_card hs
    unfold Split.g at hg
    omega
  have hxy : x ≠ y := fun h => hyI (h ▸ hxI)
  let C := rightShift B y x
  have hCI : C ∩ I = insert x (B ∩ I) := by
    ext z
    simp only [C, rightShift, mem_inter, mem_insert, mem_erase]
    by_cases hz : z = x
    · simp [hz, hxI]
    · simp only [hz, false_or]
      exact ⟨fun h => ⟨h.1.2, h.2⟩,
        fun h => ⟨⟨fun he => hyI (he ▸ h.2), h.1⟩, h.2⟩⟩
  have hCcard : C.card = a.d := (card_rightShift hyB hxB).trans hBcard
  have hC : C ∈ b.rank (-(l : ℤ)) := by
    refine mem_filter.mpr ⟨mem_slice.mpr hCcard, ?_⟩
    change ((C ∩ I).card : ℤ) - b.K = -(l : ℤ)
    rw [hCI, card_insert_of_notMem (fun h => hxB (mem_inter.mp h).1)]
    omega
  have hxC : x ∈ C := mem_insert_self _ _
  have hyC : y ∉ C := by
    simp [C, rightShift, Ne.symm hxy]
  let g := familyTest (Window.slice a.n a.d \ D)
  have hmono : ∀ σ ∈ Last.sides a.n b.m, g (σ • B) ≤ g (σ • C) := by
    intro σ hσ
    have hshift : rightShift (σ • C) (σ x) (σ y) = σ • B := by
      ext z
      obtain ⟨u, rfl⟩ := σ.surjective z
      simp only [rightShift, mem_insert, mem_erase, σ.injective.eq_iff, Last.mem_smul']
      have hne : σ u ≠ σ x ↔ u ≠ x := not_congr σ.injective.eq_iff
      rw [hne]
      change u = y ∨ u ≠ x ∧ u ∈ C ↔ u ∈ B
      simp only [C, rightShift, mem_insert, mem_erase]
      by_cases hu : u = y
      · simpa [hu] using hyB
      · by_cases hu' : u = x
        · simp [hu', hxy, hxB]
        · simp [hu, hu']
    have hlt : σ x < σ y := by
      have hxi := (Last.mem_sides.mp hσ x).mpr (mem_initialSegment.mp hxI)
      have hyi : ¬ (σ y).val < b.m :=
        fun h => hyI (mem_initialSegment.mpr ((Last.mem_sides.mp hσ y).mp h))
      change (σ x).val < (σ y).val
      omega
    have hlink : σ • C ∈ D → σ • B ∈ D := by
      intro h
      have hs := hD (σ • C) (σ x) (σ y) h (Last.mem_smul'.mpr hxC)
        (fun hy => hyC (Last.mem_smul'.mp hy)) hlt
      rwa [hshift] at hs
    have hBs : σ • B ∈ Window.slice a.n a.d :=
      mem_slice.mpr ((Last.card_smul' σ B).trans hBcard)
    have hCs : σ • C ∈ Window.slice a.n a.d :=
      mem_slice.mpr ((Last.card_smul' σ C).trans hCcard)
    by_cases hb : σ • B ∈ D
    · simp [g, familyTest, hb]
      split <;> norm_num
    · have hc : σ • C ∉ D := fun h => hb (hlink h)
      simp [g, familyTest, hb, hc, hBs, hCs]
  have h := Last.avg_mono hmono
  rw [avg_rank_rejection b D hB, avg_rank_rejection b D hC] at h
  exact h

/-- Rejection decreases as the cut rank moves farther to the left.
Feasibility is needed only at the deepest rank. -/
theorem negative_rejection_antitone {a : Parameters} (v : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (hKm : v.K ≤ v.m) (hg : 0 < v.g)
    {i j : ℕ} (hij : i ≤ j) (hj : (v.rank (-(j : ℤ))).Nonempty) :
    v.reject D j ≤ v.reject D i := by
  obtain ⟨hc, _, _, hN⟩ := Window.rank_bounds hm hK hj
  have hstep (l : ℕ) (hl : l + 1 ≤ j) : v.reject D (l + 1) ≤ v.reject D l := by
    have hne : (v.rank (-((l + 1 : ℕ) : ℤ))).Nonempty := by
      apply rank_nonempty_of_bounds hm hK <;> push_cast <;> omega
    exact reject_succ_le_of_nonempty_rank v D hD hm hKm hg l hne.choose hne.choose_spec
  have he (k : ℕ) (hik : i ≤ k) : k ≤ j → v.reject D k ≤ v.reject D i := by
    induction k, hik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hik ih =>
      intro hk
      exact (hstep k hk).trans (ih (Nat.le_of_succ_le hk))
  exact he j hij le_rfl

end WindowLong
