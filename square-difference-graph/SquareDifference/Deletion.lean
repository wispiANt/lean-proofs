module

public import Mathlib

@[expose] public section

/-!
# Deletion

Delete one vertex from every short-cycle support, keep at least `k*s` vertices, keep the independence bound
(no `k`-colouring) and kill every cycle of length at most `g`. Finite and deterministic; no
probability or density statement is proved here. Main result: `Alweiss.delete_short`.
-/

namespace Alweiss

open Finset

/-- One representative per nonempty support: a set of at most `F.card` points meeting every support.
Handles `F = ∅` and coinciding representatives (the image may be smaller than `F`). -/
theorem hitting (F : Finset (Finset ℤ)) (hFne : ∀ S ∈ F, S.Nonempty) :
    ∃ R : Finset ℤ, R.card ≤ F.card ∧ ∀ S ∈ F, ∃ x ∈ S, x ∈ R := by
  classical
  let r : Finset ℤ → ℤ := fun S => if h : S.Nonempty then h.choose else 0
  refine ⟨F.image r, Finset.card_image_le, fun S hS => ⟨r S, ?_, Finset.mem_image_of_mem r hS⟩⟩
  have h := hFne S hS
  simp only [r, h, ↓reduceDIte]
  exact h.choose_spec

/-- After removing a hitting set, no member of `F` lies inside the remainder. -/
theorem not_subset_sdiff (A R : Finset ℤ) (F : Finset (Finset ℤ))
    (hR : ∀ S ∈ F, ∃ x ∈ S, x ∈ R) : ∀ S ∈ F, ¬ S ⊆ A \ R := by
  intro S hS hsub
  obtain ⟨x, hxS, hxR⟩ := hR S hS
  exact (Finset.mem_sdiff.1 (hsub hxS)).2 hxR

/-- Ambient cycle exclusion: a cycle of the induced graph on `X` is a cycle of `G` with the same
length and support (mapped by the injective inclusion); chords of `G` inside `X` are kept by `induce`. -/
theorem induced_cycle_long (G : SimpleGraph ℤ) (A X : Finset ℤ) (F : Finset (Finset ℤ)) (g : ℕ)
    (hXA : X ⊆ A) (hX : ∀ S ∈ F, ¬ S ⊆ X)
    (hcyc : ∀ (v : ℤ) (c : G.Walk v v), c.IsCycle → c.length ≤ g →
      (∀ x ∈ c.support, x ∈ A) → c.support.toFinset ∈ F) :
    ∀ (v : (↑X : Set ℤ)) (c : (G.induce (↑X : Set ℤ)).Walk v v), c.IsCycle → g < c.length := by
  classical
  intro v c hc
  by_contra hlen
  have hlen : c.length ≤ g := not_lt.1 hlen
  have hinj : Function.Injective (SimpleGraph.Embedding.induce (G := G) (↑X : Set ℤ)).toHom :=
    (SimpleGraph.Embedding.induce (G := G) (↑X : Set ℤ)).injective
  have hc' := (SimpleGraph.Walk.isCycle_map_iff_of_injective hinj).2 hc
  have hlen' : (c.map (SimpleGraph.Embedding.induce (G := G) (↑X : Set ℤ)).toHom).length ≤ g := by
    rw [SimpleGraph.Walk.length_map]; exact hlen
  have hsupp : ∀ x ∈ (c.map (SimpleGraph.Embedding.induce (G := G) (↑X : Set ℤ)).toHom).support,
      x ∈ X := by
    intro x hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hmem := hcyc _ _ hc' hlen' (fun x hx => hXA (hsupp x hx))
  exact hX _ hmem (fun x hx => hsupp x (List.mem_toFinset.1 hx))

/-- Exclude `k` colours: a `k`-colouring of `G[X]` with `k * s ≤ |X|` has a colour class of at least
`s` vertices of `A`, which must contain an edge of `G`, hence of `G[X]`. -/
theorem not_colorable (G : SimpleGraph ℤ) (A X : Finset ℤ) (k s : ℕ) (hk : 1 ≤ k)
    (hXA : X ⊆ A) (hcard : k * s ≤ X.card)
    (hind : ∀ B ⊆ A, s ≤ B.card → ∃ x ∈ B, ∃ y ∈ B, G.Adj x y) :
    ¬ (G.induce (↑X : Set ℤ)).Colorable k := by
  classical
  rintro ⟨C⟩
  let col : ℤ → Fin k := fun x =>
    if h : x ∈ X then C ⟨x, Finset.mem_coe.2 h⟩ else ⟨0, hk⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := X) (t := (Finset.univ : Finset (Fin k))) (f := col) (n := s)
    (fun _ _ => Finset.mem_univ _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (by simpa using hcard)
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hind _ ((Finset.filter_subset _ _).trans hXA) hi
  rw [Finset.mem_filter] at hx hy
  have hadj : (G.induce (↑X : Set ℤ)).Adj ⟨x, Finset.mem_coe.2 hx.1⟩ ⟨y, Finset.mem_coe.2 hy.1⟩ := by
    simpa using hxy
  apply C.valid hadj
  have h1 := hx.2
  have h2 := hy.2
  simp only [col, hx.1, hy.1, ↓reduceDIte] at h1 h2
  rw [h1, h2]

/-- Main result. -/
theorem delete_short (G : SimpleGraph ℤ) (A : Finset ℤ) (F : Finset (Finset ℤ)) (k g s : ℕ)
    (hk : 3 ≤ k) (_hg : 3 ≤ g) (_hs : 1 ≤ s)
    (hA : A.card = 2 * k * s) (hF : F.card ≤ k * s)
    (hFne : ∀ S ∈ F, S.Nonempty) (_hFA : ∀ S ∈ F, S ⊆ A)
    (hcyc : ∀ (v : ℤ) (c : G.Walk v v), c.IsCycle → c.length ≤ g →
      (∀ x ∈ c.support, x ∈ A) → c.support.toFinset ∈ F)
    (hind : ∀ B ⊆ A, s ≤ B.card → ∃ x ∈ B, ∃ y ∈ B, G.Adj x y) :
    ∃ X : Finset ℤ, X ⊆ A ∧ k * s ≤ X.card ∧
      ¬ (G.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (G.induce (↑X : Set ℤ)).Walk v v), c.IsCycle → g < c.length := by
  classical
  obtain ⟨R, hRc, hR⟩ := hitting F hFne
  have hXA : A \ R ⊆ A := Finset.sdiff_subset
  have hcard : k * s ≤ (A \ R).card := by
    have h1 : A.card - R.card ≤ (A \ R).card := Finset.le_card_sdiff R A
    have h2 : 2 * k * s = k * s + k * s := by ring
    omega
  exact ⟨A \ R, hXA, hcard, not_colorable G A _ k s (by omega) hXA hcard hind,
    induced_cycle_long G A _ F g hXA (not_subset_sdiff A R F hR) hcyc⟩

end Alweiss
