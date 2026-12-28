module

public import Joined.Last.Avg
public import Joined.Window.Basic

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowRanks

/-- Conditional acceptance given membership of a fixed label at a rank. -/
noncomputable def rankLink {a : Parameters} (b : Split a) (D : Family a.n)
    (j : ℤ) (x : Fin a.n) : ℝ :=
  (((b.rank j).filter (fun X => x ∈ X ∧ X ∈ D)).card : ℝ) /
    ((b.rank j).filter (fun X => x ∈ X)).card

private theorem same_part_swap {n m : ℕ} (x y : Fin n)
    (hs : x.val < m ↔ y.val < m) : Equiv.swap x y ∈ Last.sides n m := by
  classical
  apply Last.mem_sides.mpr
  intro z
  simp only [Equiv.swap_apply_def]
  split
  · subst z; exact hs.symm
  · split
    · subst z; exact hs
    · rfl

private theorem swap_rank_mem {a : Parameters} (b : Split a) (j : ℤ)
    (x y : Fin a.n) (hs : x.val < b.m ↔ y.val < b.m)
    {X : Row a.n} (hX : X ∈ b.rank j) : Equiv.swap x y • X ∈ b.rank j := by
  have hside := same_part_swap x y hs
  obtain ⟨hcard, hoff⟩ := mem_filter.mp hX
  apply mem_filter.mpr
  constructor
  · exact mem_slice.mpr ((Last.card_smul' _ _).trans (mem_slice.mp hcard))
  · change (((Equiv.swap x y • X) ∩ Last.inside a.n b.m).card : ℤ) - b.K = j
    rw [Last.smul_inter_inside hside, Last.card_smul']
    exact hoff

private theorem same_part_link_denom {a : Parameters} (b : Split a) (j : ℤ)
    (x y : Fin a.n) (hs : x.val < b.m ↔ y.val < b.m) :
    ((b.rank j).filter (fun X => x ∈ X)).card =
      ((b.rank j).filter (fun X => y ∈ X)).card := by
  classical
  let σ := Equiv.swap x y
  have htransport (u v : Fin a.n) (h : u.val < b.m ↔ v.val < b.m) :
      ∀ X ∈ (b.rank j).filter (fun X => u ∈ X), Equiv.swap u v • X ∈
        (b.rank j).filter (fun X => v ∈ X) := by
    intro X hX
    obtain ⟨hr, hu⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨swap_rank_mem b j u v h hr,
      by simpa using (Last.mem_smul'.mpr hu : Equiv.swap u v u ∈ Equiv.swap u v • X)⟩
  refine card_bij' (fun X _ => σ • X) (fun Y _ => σ • Y) (htransport x y hs) ?_ ?_ ?_
  · simpa [σ, Equiv.swap_comm y x] using htransport y x hs.symm
  · intro X _
    rw [← mul_smul]
    simp [σ]
  · intro Y _
    rw [← mul_smul]
    simp [σ]

private theorem swap_row_if_both {n : ℕ} {X : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∈ X) : Equiv.swap x y • X = X := by
  ext z
  rw [Last.mem_smul_iff]
  change Equiv.swap x y z ∈ X ↔ z ∈ X
  by_cases h₁ : z = x
  · simp [h₁, hx, hy]
  · by_cases h₂ : z = y
    · simp [h₂, hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem swap_row_if_one {n : ℕ} {X : Row n} {x y : Fin n}
    (hx : x ∈ X) (hy : y ∉ X) : Equiv.swap x y • X = rightShift X x y := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  ext z
  rw [Last.mem_smul_iff]
  change Equiv.swap x y z ∈ X ↔ z ∈ insert y (X.erase x)
  by_cases h₁ : z = x
  · simp [h₁, hy, hxy]
  · by_cases h₂ : z = y
    · simp [h₂, hx]
    · simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂]

/-- LR 2.4 in the rank notation of §23.1: the conditional acceptance
fraction is nondecreasing on each part of the cut. -/
theorem rankLink_mono {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (j : ℤ) {x y : Fin a.n} (hxy : x ≤ y)
    (hs : x.val < b.m ↔ y.val < b.m) :
    rankLink b D j x ≤ rankLink b D j y := by
  classical
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  let S (u : Fin a.n) := (b.rank j).filter (fun X => u ∈ X ∧ X ∈ D)
  let σ := Equiv.swap x y
  have hnum : (S x).card ≤ (S y).card := by
    apply card_le_card_of_injOn (fun X => σ • X)
    · intro X hX
      obtain ⟨hr, hx, hd⟩ := mem_filter.mp hX
      have hry : σ • X ∈ b.rank j := swap_rank_mem b j x y hs hr
      have hy : y ∈ σ • X := by
        rw [← Equiv.swap_apply_left x y]
        exact Last.mem_smul'.mpr hx
      refine mem_filter.mpr ⟨hry, hy, ?_⟩
      by_cases hyX : y ∈ X
      · simpa only [σ, swap_row_if_both hx hyX] using hd
      · simpa only [σ, swap_row_if_one hx hyX] using hD X x y hd hx hyX hlt
    · exact (MulAction.injective σ).injOn
  unfold rankLink
  rw [same_part_link_denom b j x y hs]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

/-- The labels below the link threshold form an initial segment within
either part. -/
theorem rankLink_bad_downward {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (j : ℤ) {ε : ℝ} {x y : Fin a.n}
    (hxy : x ≤ y) (hs : x.val < b.m ↔ y.val < b.m)
    (hy : rankLink b D j y < ε) : rankLink b D j x < ε :=
  (rankLink_mono b D hD j hxy hs).trans_lt hy

end WindowRanks
