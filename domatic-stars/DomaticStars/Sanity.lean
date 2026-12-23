module

public import DomaticStars.Conjecture

@[expose] public section

/-! # Sanity checks on the definitions (not used in the main proof) -/

namespace DomaticStars
open Finset SimpleGraph

instance (r : ℕ) : DecidableRel (doubleStar r).Adj := fun x y =>
  inferInstanceAs (Decidable ((x.1 ≠ y.1 ∧ x.2 = none ∧ y.2 = none) ∨
    (x.1 = y.1 ∧ ((x.2 = none ∧ y.2 ≠ none) ∨ (x.2 ≠ none ∧ y.2 = none)))))

/-- `S(1,1)` is the path on four vertices. -/
theorem doubleStar_one_iso : Nonempty (doubleStar 1 ≃g pathGraph 4) := by
  let f : Bool × Option (Fin 1) → Fin 4 := fun x => match x with
    | (true, some _) => 0
    | (true, none) => 1
    | (false, none) => 2
    | (false, some _) => 3
  have hf : Function.Bijective f := by decide
  refine ⟨⟨Equiv.ofBijective f hf, fun {a b} => ?_⟩⟩
  change (pathGraph 4).Adj (f a) (f b) ↔ _
  rw [pathGraph_adj]
  revert a b
  decide

/-- `S(r,r)` has `2r + 2` vertices. -/
theorem card_doubleStar (r : ℕ) : Fintype.card (Bool × Option (Fin r)) = 2 * r + 2 := by
  simp; ring

/-- Each centre of `S(r,r)` has degree `r + 1`. -/
theorem degree_centre (r : ℕ) (b : Bool) : (doubleStar r).degree (b, none) = r + 1 := by
  have : (doubleStar r).neighborFinset (b, none) =
      insert (!b, none) ((univ : Finset (Fin r)).image fun i => (b, some i)) := by
    ext ⟨c, o⟩
    rw [mem_neighborFinset]
    rcases o with _ | i <;> cases b <;> cases c <;> simp [doubleStar]
  rw [← card_neighborFinset_eq_degree, this, card_insert_of_notMem (by simp),
    card_image_of_injective _ fun i j h => by simpa using h]
  simp

/-- Each leaf of `S(r,r)` has degree one. -/
theorem degree_leaf (r : ℕ) (b : Bool) (i : Fin r) : (doubleStar r).degree (b, some i) = 1 := by
  have : (doubleStar r).neighborFinset (b, some i) = {(b, none)} := by
    ext ⟨c, o⟩
    rw [mem_neighborFinset]
    rcases o with _ | j <;> cases b <;> cases c <;> simp [doubleStar]
  rw [← card_neighborFinset_eq_degree, this, card_singleton]

lemma dist_centre_le (r : ℕ) (x : Bool × Option (Fin r)) :
    (doubleStar r).Reachable x (x.1, none) ∧ (doubleStar r).dist x (x.1, none) ≤ 1 := by
  obtain ⟨b, _ | i⟩ := x
  · exact ⟨Reachable.refl _, by simp⟩
  · have h : (doubleStar r).Adj (b, some i) (b, none) := by simp [doubleStar]
    exact ⟨h.reachable, (dist_eq_one_iff_adj.2 h).le⟩

lemma dist_centres_le (r : ℕ) (b c : Bool) :
    (doubleStar r).Reachable (b, none) (c, none) ∧
      (doubleStar r).dist (b, none) (c, none) ≤ 1 := by
  by_cases hbc : b = c
  · subst hbc; exact ⟨Reachable.refl _, by simp⟩
  · have h : (doubleStar r).Adj (b, none) (c, none) := by simp [doubleStar, hbc]
    exact ⟨h.reachable, (dist_eq_one_iff_adj.2 h).le⟩

lemma doubleStar_connected (r : ℕ) : (doubleStar r).Connected :=
  ⟨fun x y => (dist_centre_le r x).1.trans
    ((dist_centres_le r x.1 y.1).1.trans (dist_centre_le r y).1.symm)⟩

/-- `S(r,r)` is a tree, so the hypotheses of the sufficiency theorem hold for it. -/
theorem doubleStar_isTree (r : ℕ) : (doubleStar r).IsTree := by
  refine isTree_iff_connected_and_card.2 ⟨doubleStar_connected r, ?_⟩
  have h := (doubleStar r).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_option, degree_centre, degree_leaf, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_doubleStar, ← edgeFinset_card]
  omega

/-- `S(r,r)` has diameter at most three. -/
theorem doubleStar_diam_le (r : ℕ) : (doubleStar r).diam ≤ 3 := by
  obtain ⟨x, y, h⟩ := (doubleStar r).exists_dist_eq_diam
  rw [← h]
  have hc := doubleStar_connected r
  have h1 := hc.dist_triangle (u := x) (v := (x.1, none)) (w := y)
  have h2 := hc.dist_triangle (u := (x.1, none)) (v := (y.1, none)) (w := y)
  have h3 := (dist_centre_le r x).2
  have h4 := (dist_centres_le r x.1 y.1).2
  have h5 := (dist_centre_le r y).2
  rw [dist_comm] at h5
  omega

/-- Complete graphs have no induced `S(r,r)` for `r ≥ 1`, so this exclusion alone allows every
finite minimum degree. -/
theorem inducedFree_top {V : Type*} {r : ℕ} (hr : 1 ≤ r) :
    InducedFree (doubleStar r) (⊤ : SimpleGraph V) := by
  refine ⟨fun g => ?_⟩
  have h : ¬ (doubleStar r).Adj (true, none) (false, some ⟨0, hr⟩) := by simp [doubleStar]
  rw [← g.map_adj_iff, top_adj, not_not] at h
  simpa using g.injective h

/-- Complete graphs attain the bound `δ + 1`. -/
theorem domaticNumber_top (n : ℕ) [NeZero n] : domaticNumber (⊤ : SimpleGraph (Fin n)) = n := by
  have hn : 1 ≤ n := NeZero.one_le
  refine le_antisymm ?_ (HasDisjointDominating.le_domaticNumber
    ((hasDisjointDominating_iff_colouring _ hn).2 ⟨id, fun v i => ⟨i, ?_, rfl⟩⟩))
  · have h := domaticNumber_le (⊤ : SimpleGraph (Fin n))
    have h2 : (⊤ : SimpleGraph (Fin n)).minDegree < n := by
      simpa using (⊤ : SimpleGraph (Fin n)).minDegree_lt_card
    omega
  · by_cases h : i = v
    · exact Or.inl h
    · exact Or.inr (Ne.symm h)

end DomaticStars
