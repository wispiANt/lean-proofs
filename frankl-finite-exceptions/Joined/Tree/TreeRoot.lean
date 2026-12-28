module

public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

open Finset Window

namespace WindowTree

/-- A prefix of a finite order on one part of the ground set. -/
def orderPrefix {m n : ℕ} (σ : Fin m ↪ Fin n) (k : ℕ) : Row n :=
  (univ.filter fun i : Fin m => i.val < k).map σ

/-- A suffix of a finite order on one part of the ground set. -/
def orderSuffix {m n : ℕ} (σ : Fin m ↪ Fin n) (k : ℕ) : Row n :=
  (univ.filter fun i : Fin m => m - k ≤ i.val).map σ

theorem rootParts_missing_from_union {m N n ai bi ao bo : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hi : ai + bi ≤ m) (ho : N ≤ ao + bo) :
    (((univ.map σ) ∪ (univ.map τ)) \ ((orderPrefix σ ai ∪ orderSuffix σ bi) ∪
      (orderPrefix τ ao ∪ orderSuffix τ bo))).card ≤ m - (ai + bi) := by
  let gap := (univ.filter fun i : Fin m => ai ≤ i.val ∧ i.val < m - bi).map σ
  have hcover : ((univ.map σ) ∪ (univ.map τ)) \ ((orderPrefix σ ai ∪ orderSuffix σ bi) ∪
      (orderPrefix τ ao ∪ orderSuffix τ bo)) ⊆ gap := by
    intro x hx
    obtain ⟨hpart, hx⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hpart with h | h
    · obtain ⟨i, _, rfl⟩ := mem_map.mp h
      apply mem_map.mpr
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      constructor
      · by_contra! hh
        exact hx (mem_union_left _ (mem_union_left _
          (mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩)))
      · by_contra! hh
        exact hx (mem_union_left _ (mem_union_right _
          (mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩)))
    · obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exfalso
      apply hx
      apply mem_union_right
      by_cases hlt : i.val < ao
      · exact mem_union_left _ (mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
  refine (card_le_card hcover).trans ?_
  rw [show gap.card = (univ.filter fun i : Fin m => ai ≤ i.val ∧ i.val < m - bi).card by
    simp [gap]]
  let f : Fin m → ℕ := fun i => i.val - ai
  have hmap : ∀ i ∈ (univ.filter fun i : Fin m => ai ≤ i.val ∧ i.val < m - bi),
      f i ∈ range (m - (ai + bi)) := by
    intro i hi'
    have hh := (mem_filter.mp hi').2
    simp only [mem_range, f]
    omega
  have hinj : Set.InjOn f ↑(univ.filter fun i : Fin m => ai ≤ i.val ∧ i.val < m - bi) := by
    intro i hi' j hj' heq
    have hi₁ := (mem_filter.mp (mem_coe.mp hi')).2.1
    have hj₁ := (mem_filter.mp (mem_coe.mp hj')).2.1
    apply Fin.ext
    simp only [f] at heq
    omega
  simpa using card_le_card_of_injOn f hmap hinj

theorem rootParts_missing {m N n ai bi ao bo : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hparts : (univ.map σ) ∪ (univ.map τ) = univ)
    (hi : ai + bi ≤ m) (ho : N ≤ ao + bo) :
    (univ \ ((orderPrefix σ ai ∪ orderSuffix σ bi) ∪
      (orderPrefix τ ao ∪ orderSuffix τ bo))).card ≤ m - (ai + bi) := by
  simpa only [hparts] using rootParts_missing_from_union σ τ hi ho

/-- At the root threshold the inside gap and the exchange losses together
leave fewer than t labels uncovered. -/
theorem root_repair_contradiction {a : Parameters} {D : Family a.n}
    {m N K z ai bi ao bo : ℕ} (hD : Admissible a D)
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ.map σ) ∪ (univ.map τ) = univ)
    (hwidth : m = a.t + a.r * K) (hcut : ai + bi = a.r * K + z)
    (hz : z ≤ a.t) (ho : N ≤ ao + bo)
    (pre post : Fin a.r → Row a.n) (hpost : ∀ i, post i ∈ D)
    (hcover : (orderPrefix σ ai ∪ orderSuffix σ bi) ∪
      (orderPrefix τ ao ∪ orderSuffix τ bo) ⊆ univ.biUnion pre)
    (hrepair : (∑ i, (pre i \ post i).card) < z) : False := by
  let pool := (orderPrefix σ ai ∪ orderSuffix σ bi) ∪
    (orderPrefix τ ao ∪ orderSuffix τ bo)
  let lost := univ.biUnion fun i => pre i \ post i
  let uncovered : Row a.n := univ.filter fun x => ∀ i, x ∉ post i
  have hle : (univ \ pool).card ≤ a.t - z := by
    have h := rootParts_missing σ τ hparts (show ai + bi ≤ m by omega) ho
    convert h using 1
    omega
  have hs : uncovered ⊆ (univ \ pool) ∪ lost := by
    intro x hx
    by_cases hp : x ∈ pool
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hcover hp)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i, mem_univ _, mem_sdiff.mpr ⟨hi, (mem_filter.mp hx).2 i⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hp⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hl : lost.card ≤ ∑ i, (pre i \ post i).card := card_biUnion_le
  have ha : a.t ≤ uncovered.card := hD.2 post hpost
  omega

/-- Lower the integer cutoffs to the root threshold without dropping below
either group's first nonartificial offset. -/
theorem lower_root_cutoffs {lo₁ lo₂ x y z : ℤ}
    (h₁ : lo₁ ≤ x) (h₂ : lo₂ ≤ y) (hlo : lo₁ + lo₂ ≤ z) (hz : z ≤ x + y) :
    ∃ x' y' : ℤ, lo₁ ≤ x' ∧ x' ≤ x ∧ lo₂ ≤ y' ∧ y' ≤ y ∧ x' + y' = z := by
  refine ⟨max lo₁ (z - y), z - max lo₁ (z - y), le_max_left .., ?_, ?_, ?_, by ring⟩
  · omega
  · omega
  · omega

end WindowTree
