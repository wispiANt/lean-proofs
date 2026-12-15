module

public import Mathlib
public import SquareDifference.Defs
public import SquareDifference.CycleBudget
public import SquareDifference.CycleCoverage
public import SquareDifference.FiniteSarkozy

@[expose] public section

/-!
# From a majority of dense samples to an induced subgraph

From a natural-number majority of dense samples to an induced subgraph of the square-difference
graph on ℤ with chromatic number above `k` and girth above `g`.

Step 1 (`induced_of_int_good`): the integer-side assembly. With `U` the cast image of
`range (B^2)` and `F = supportFamily B U g`, `select_delete` is applied with `hcyc` from
`cycle_coverage`/`range_diameter`, `hFU`/`hFcard`/`hFne` from `mem_supportFamily`, `hlayer`
from `support_count` at `T = t^g`, and `hbud` from `weighted_budget`. Only the good-family
assumptions of `select_delete` remain.

Step 2 (`induced_of_majority`): the natural samples are mapped by the injective cast; the majority
survives because both totals are `Nat.choose N r` and the image map on samples is injective. A subset
of a cast sample is pulled back by filtering, and a failure of `SqDiffFree` gives an edge.
-/

namespace Alweiss

open Finset

/-- The cast ℕ → ℤ, written as the lambda used throughout. -/
theorem cast_injective' : Function.Injective (fun i : ℕ => (i : ℤ)) :=
  fun a b h => by simpa using h

theorem squareGraph_adj (x y : ℤ) :
    squareGraph.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2 := Iff.rfl

/-- **Step 1.** The integer-side assembly; only the good-family assumptions of `select_delete` remain. -/
theorem induced_of_int_good (k g t B : ℕ) (hk : 3 ≤ k) (hg : 3 ≤ g) (ht : 1 ≤ t)
    (hB : B = t ^ (2 * g)) (hr : 2 * k * (B * t) ≤ B ^ 2)
    (hthr : 2 * (g + 1) * (2 ^ 32 * 2 ^ g) * (2 * k) ^ g ≤ k * t)
    (Good : Finset (Finset ℤ))
    (hGood : Good ⊆ ((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))).powersetCard (2 * k * (B * t)))
    (hind : ∀ A ∈ Good, ∀ S ⊆ A, B * t ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, squareGraph.Adj x y)
    (hhalf : (((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))).powersetCard (2 * k * (B * t))).card
      < 2 * Good.card) :
    ∃ X : Finset ℤ, ¬ (squareGraph.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (squareGraph.induce (↑X : Set ℤ)).Walk v v),
        c.IsCycle → g < c.length := by
  have hUc : ((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))).card = B ^ 2 := by
    rw [card_image_of_injective _ cast_injective', card_range]
  have hFU : ∀ S ∈ supportFamily B ((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))) g,
      S ⊆ (range (B ^ 2)).image (fun i : ℕ => (i : ℤ)) :=
    fun _ hS => (mem_supportFamily.mp hS).1
  have hFcard : ∀ S ∈ supportFamily B ((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))) g,
      3 ≤ S.card ∧ S.card ≤ g :=
    fun _ hS => ⟨(mem_supportFamily.mp hS).2.1, (mem_supportFamily.mp hS).2.2.1⟩
  have hlayer : ∀ ℓ ∈ Finset.Icc 3 g,
      ((supportFamily B ((range (B ^ 2)).image (fun i : ℕ => (i : ℤ))) g).filter
        (fun S => S.card = ℓ)).card ≤ (2 ^ 32 * 2 ^ g) * t ^ g * B ^ ℓ := by
    intro ℓ hℓ
    obtain ⟨h3, hℓg⟩ := Finset.mem_Icc.mp hℓ
    exact support_count (t ^ g) B g ℓ _ (by rw [hB]; ring) (Nat.one_le_pow _ _ ht) hUc h3 hℓg
  have hbud := weighted_budget k g t (2 ^ 32 * 2 ^ g) B (B * t) _ _ hk hg ht hB rfl hUc
    (by rw [hUc]; exact hr) hFU hFcard hlayer hthr
  obtain ⟨X, -, -, hX⟩ := select_delete squareGraph _ _ Good k g (B * t) hk hg
    (Nat.mul_pos (by rw [hB]; exact pow_pos (by omega) _) (by omega)) (by rw [hUc]; exact hr) hGood
    (fun S hS => Finset.card_pos.mp (by have := (hFcard S hS).1; omega)) hFU
    (cycle_coverage squareGraph (fun _ _ => Iff.rfl) B g _ (range_diameter B))
    hind hhalf hbud
  exact ⟨X, hX⟩

/-- The cast ℕ → ℤ is injective on finsets under `image`. -/
theorem image_cast_injective :
    Function.Injective (fun A : Finset ℕ => A.image (fun i : ℕ => (i : ℤ))) := by
  intro A A' h
  ext a
  have := congrArg (fun S : Finset ℤ => (a : ℤ) ∈ S) h
  simpa using this

/-- Strict majority survives the cast: both totals are `Nat.choose N r`. -/
theorem cast_majority (N r : ℕ) (Good : Finset (Finset ℕ))
    (hhalf : ((range N).powersetCard r).card < 2 * Good.card) :
    (((range N).image (fun i : ℕ => (i : ℤ))).powersetCard r).card <
      2 * (Good.image (fun A : Finset ℕ => A.image (fun i : ℕ => (i : ℤ)))).card := by
  rw [card_powersetCard, card_image_of_injective _ cast_injective', card_range,
    card_image_of_injective _ image_cast_injective]
  rwa [card_powersetCard, card_range] at hhalf

/-- The cast sample of a good natural sample stays in the integer sample space. -/
theorem cast_mem_powersetCard (N r : ℕ) (A : Finset ℕ) (hA : A ∈ (range N).powersetCard r) :
    A.image (fun i : ℕ => (i : ℤ)) ∈ ((range N).image (fun i : ℕ => (i : ℤ))).powersetCard r := by
  rw [mem_powersetCard] at hA ⊢
  exact ⟨image_subset_image hA.1, by
    rw [card_image_of_injective _ cast_injective', hA.2]⟩

/-- Pull back a subset of a cast sample: filtering `A` gives exactly that subset. -/
theorem pullback_image (A : Finset ℕ) (T : Finset ℤ) (hT : T ⊆ A.image (fun i : ℕ => (i : ℤ))) :
    (A.filter (fun a : ℕ => (a : ℤ) ∈ T)).image (fun i : ℕ => (i : ℤ)) = T := by
  ext z
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, rfl⟩
    exact ha
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hT hz)
    exact ⟨a, ⟨ha, hz⟩, rfl⟩

/-- A positive square gap in ℕ is an edge of `squareGraph` after the cast. -/
theorem cast_edge (a d : ℕ) (hd : 0 < d) :
    squareGraph.Adj (((a + d * d : ℕ)) : ℤ) (a : ℤ) := by
  refine ⟨(d : ℤ), by exact_mod_cast hd.ne', ?_⟩
  have h : (((a + d * d : ℕ)) : ℤ) - (a : ℤ) = (d : ℤ) ^ 2 := by push_cast; ring
  rw [h, abs_of_nonneg (by positivity)]

/-- The `hind` premise of `select_delete` for a cast sample, from the natural density property of the sample. -/
theorem edge_of_dense (A : Finset ℕ) (h : ℕ)
    (hA : ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) :
    ∀ T ⊆ A.image (fun i : ℕ => (i : ℤ)), 2 * h ≤ T.card →
      ∃ x ∈ T, ∃ y ∈ T, squareGraph.Adj x y := by
  intro T hT hc
  have himg := pullback_image A T hT
  have hcard : (A.filter (fun a : ℕ => (a : ℤ) ∈ T)).card = T.card := by
    conv_rhs => rw [← himg]
    rw [card_image_of_injective _ cast_injective']
  have hnf := hA _ (filter_subset _ _) (by rw [hcard]; exact hc)
  unfold SqDiffFree at hnf
  push Not at hnf
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := hnf
  exact ⟨_, (mem_filter.mp hb).2, _, (mem_filter.mp ha).2, cast_edge a d hd⟩

/-- **Step 2.** With `B = t^(2g)`, `N = B^2`, `s = B t = 2h`, `C = 2^32 2^g`, a strict majority
of dense natural `4kh`-samples of `range N` gives an induced subgraph of `squareGraph` that is not
`k`-colourable and has no cycle of length at most `g`. -/
theorem induced_of_majority (k g t h : ℕ) (hk : 3 ≤ k) (hg : 3 ≤ g) (ht : 1 ≤ t)
    (hs : t ^ (2 * g) * t = 2 * h) (hN : 4 * k * h ≤ (t ^ (2 * g)) ^ 2)
    (hthr : 2 * (g + 1) * (2 ^ 32 * 2 ^ g) * (2 * k) ^ g ≤ k * t)
    (Good : Finset (Finset ℕ))
    (hGood : Good ⊆ (range ((t ^ (2 * g)) ^ 2)).powersetCard (4 * k * h))
    (hhalf : ((range ((t ^ (2 * g)) ^ 2)).powersetCard (4 * k * h)).card < 2 * Good.card)
    (hdense : ∀ A ∈ Good, ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) :
    ∃ X : Finset ℤ, ¬ (squareGraph.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (squareGraph.induce (↑X : Set ℤ)).Walk v v),
        c.IsCycle → g < c.length := by
  have hr : 2 * k * (t ^ (2 * g) * t) = 4 * k * h := by rw [hs]; ring
  refine induced_of_int_good k g t (t ^ (2 * g)) hk hg ht rfl (by rw [hr]; exact hN) hthr
    (Good.image (fun A : Finset ℕ => A.image (fun i : ℕ => (i : ℤ)))) ?_ ?_ ?_
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    rw [hr]
    exact cast_mem_powersetCard _ _ A (hGood hA)
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    intro S hS hc
    exact edge_of_dense A h (hdense A hA) S hS (by rw [← hs]; exact hc)
  · rw [hr]
    exact cast_majority _ _ Good hhalf

end Alweiss
