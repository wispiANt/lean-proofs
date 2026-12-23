module

public import ArStar.Arc
public import ArStar.Basic

@[expose] public section

/-! The arcs of a cyclic order of `n` points receive at most `n - 1` colours. -/

namespace ArStar

open Finset

variable {n : ℕ}

/-- The points `i, ..., j-1`. -/
def block (n i j : ℕ) : Finset (Fin n) := univ.filter fun x => i ≤ x.val ∧ x.val < j

@[simp] lemma mem_block {i j : ℕ} {x : Fin n} : x ∈ block n i j ↔ i ≤ x.val ∧ x.val < j := by
  simp [block]

/-- Colours of the blocks inside `0, ..., j-1`. -/
def blockColours (f : Finset (Fin n) → ℕ) (j : ℕ) : Finset ℕ :=
  ((range (j + 1) ×ˢ range (j + 1)).filter fun q => q.1 < q.2).image fun q => f (block n q.1 q.2)

lemma mem_blockColours {f : Finset (Fin n) → ℕ} {j c : ℕ} :
    c ∈ blockColours f j ↔ ∃ p q, p < q ∧ q ≤ j ∧ f (block n p q) = c := by
  simp only [blockColours, mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨p, q, h3, by omega, h4⟩
  · rintro ⟨p, q, h1, h2, h3⟩; exact ⟨p, q, ⟨⟨by omega, by omega⟩, h1⟩, h3⟩

/-- One more point adds at most one colour. -/
lemma card_blockColours_step {f : Finset (Fin n) → ℕ} (hf : Good f) (j : ℕ) (hj : j + 1 < n) :
    ((blockColours f (j + 1)) \ blockColours f j).card ≤ 1 := by
    have hne : ∀ p q, p < q → q ≤ j + 1 → block n p q ≠ ∅ := by
      intro p q h1 h2 h
      have : (⟨p, by omega⟩ : Fin n) ∈ block n p q := by simp [h1]
      rw [h] at this; simp at this
    rw [card_le_one]
    intro c hc d hd
    rw [mem_sdiff] at hc hd
    obtain ⟨p, q, h1, h2, h3⟩ := mem_blockColours.1 hc.1
    have h4 := hc.2
    obtain ⟨p', q', h1', h2', h3'⟩ := mem_blockColours.1 hd.1
    have h4' := hd.2
    have hq : q = j + 1 := by
      by_contra h; exact h4 (mem_blockColours.2 ⟨p, q, h1, by omega, h3⟩)
    have hq' : q' = j + 1 := by
      by_contra h; exact h4' (mem_blockColours.2 ⟨p', q', h1', by omega, h3'⟩)
    subst hq hq'
    have main : ∀ p p', p < p' → p' < j + 1 → f (block n p (j + 1)) ∉ blockColours f j →
        f (block n p' (j + 1)) ∉ blockColours f j →
        f (block n p (j + 1)) = f (block n p' (j + 1)) := by
      intro p p' hp hp' a1 a2
      have hu : block n p p' ∪ block n p' (j + 1) = block n p (j + 1) := by
        ext x; simp only [mem_union, mem_block]; omega
      have hd : Disjoint (block n p p') (block n p' (j + 1)) := by
        rw [Finset.disjoint_left]; intro x hx hx'
        rw [mem_block] at hx hx'; omega
      have hin : f (block n p p') ∈ blockColours f j :=
        mem_blockColours.2 ⟨p, p', hp, by omega, rfl⟩
      have hun : block n p (j + 1) ≠ univ := by
        intro h
        have : (⟨j + 1, hj⟩ : Fin n) ∈ block n p (j + 1) := h ▸ mem_univ _
        rw [mem_block] at this
        simp at this
      have := hf.tri _ _ (hne p p' hp (by omega)) (hne p' (j + 1) hp' le_rfl) hd (by rw [hu]; exact hun)
        (fun h => a2 (h ▸ hin))
      rw [hu] at this
      rcases this with h | h
      · exact absurd (h ▸ hin) a1
      · exact h
    rw [← h3, ← h3']
    rcases lt_trichotomy p p' with h | h | h
    · exact main p p' h h1' (h3 ▸ h4) (h3' ▸ h4')
    · rw [h]
    · exact (main p' p h h1 (h3' ▸ h4') (h3 ▸ h4)).symm

lemma card_blockColours {f : Finset (Fin n) → ℕ} (hf : Good f) :
    ∀ j, j < n → (blockColours f j).card ≤ j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨p, q, h1, h2, -⟩ := mem_blockColours.1 hc
    omega
  | succ j ih =>
    intro hj
    have key := card_blockColours_step hf j hj
    have h5 : blockColours f (j + 1) ⊆ blockColours f j ∪ (blockColours f (j + 1) \ blockColours f j) := by
      intro c hc; rw [mem_union, mem_sdiff]; tauto
    have := card_le_card h5
    have := card_union_le (blockColours f j) (blockColours f (j + 1) \ blockColours f j)
    have := ih (by omega)
    omega

lemma arc_colour {f : Finset (Fin n) → ℕ} (hf : Good f) {A : Finset (Fin n)} (hA : IsArc A)
    (h0 : A ≠ ∅) (h1 : A ≠ univ) : f A ∈ blockColours f (n - 1) := by
  obtain ⟨s, hs⟩ := hA
  have hs2 := s.2
  have hc0 : 0 < A.card := card_pos.2 (nonempty_iff_ne_empty.2 h0)
  have hcn : A.card < n := by
    have := card_lt_card (ssubset_univ_iff.2 h1)
    simpa using this
  by_cases h : s.val + A.card < n
  · refine mem_blockColours.2 ⟨s.val, s.val + A.card, by omega, by omega, ?_⟩
    congr 1
    conv_rhs => rw [hs]
    ext x
    have := x.2
    rw [mem_block, mem_arc]; unfold pos
    split_ifs <;> omega
  · refine mem_blockColours.2 ⟨s.val + A.card - n, s.val, by omega, by omega, ?_⟩
    rw [← hf.compl A h0 h1]
    congr 1
    conv_rhs => rw [hs]
    ext x
    have := x.2
    rw [mem_compl, mem_block, mem_arc]; unfold pos
    split_ifs <;> omega

/-- At most `n-1` colours on arcs. -/
lemma card_arc_colours {f : Finset (Fin n) → ℕ} (hf : Good f) (hn : 0 < n) (J : Finset ℕ)
    (A : ℕ → Finset (Fin n)) (h : ∀ i ∈ J, IsArc (A i) ∧ A i ≠ ∅ ∧ A i ≠ univ ∧ f (A i) = i) :
    J.card ≤ n - 1 := by
  refine (card_le_card fun i hi => ?_).trans (card_blockColours hf (n - 1) (by omega))
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  rw [← h4]
  exact arc_colour hf h1 h2 h3

/-- If the blocks inside `0, ..., j-1` have the largest possible number of colours, every colour class
is bipartite. -/
lemma blockColours_bipartite {f : Finset (Fin n) → ℕ} (hf : Good f) (c : ℕ) :
    ∀ j, j < n → j ≤ (blockColours f j).card →
      ∃ χ : ℕ → Bool, ∀ p q, p < q → q ≤ j → f (block n p q) = c → χ p ≠ χ q := by
  classical
  intro j
  induction j with
  | zero => intro _ _; exact ⟨fun _ => true, fun p q h1 h2 => by omega⟩
  | succ j ih =>
    intro hj hcard
    obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → Bool, ∀ p q, p < q → q ≤ j → f (block n p q) = c → χ p ≠ χ q := by
      by_cases h : j ≤ (blockColours f j).card
      · exact ih (by omega) h
      · exfalso
        -- one more point adds at most one colour
        have h5 : blockColours f (j + 1) ⊆ blockColours f j ∪ (blockColours f (j + 1) \ blockColours f j) := by
          intro c hc; rw [mem_union, mem_sdiff]; tauto
        have := card_le_card h5
        have := card_union_le (blockColours f j) (blockColours f (j + 1) \ blockColours f j)
        have := card_blockColours_step hf j hj
        omega
    -- a new colour
    obtain ⟨d, hd1, hd2⟩ : ∃ d ∈ blockColours f (j + 1), d ∉ blockColours f j := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show blockColours f (j + 1) ⊆ blockColours f j from hcon)
      have := card_blockColours hf j (by omega)
      omega
    obtain ⟨y, q, hy, hq, hyd⟩ := mem_blockColours.1 hd1
    have hq' : q = j + 1 := by
      by_contra h; exact hd2 (mem_blockColours.2 ⟨y, q, hy, by omega, hyd⟩)
    subst hq'
    by_cases hcd : c = d
    · subst hcd
      refine ⟨fun p => decide (p = j + 1), fun p q h1 h2 h3 => ?_⟩
      have : q = j + 1 := by
        by_contra h; exact hd2 (mem_blockColours.2 ⟨p, q, h1, by omega, h3⟩)
      subst this
      simp; omega
    · refine ⟨fun p => if p = j + 1 then χ y else χ p, fun p q h1 h2 h3 => ?_⟩
      by_cases hqj : q = j + 1
      · subst hqj
        have hp : p ≠ j + 1 := by omega
        simp only [hp, ite_false, ite_true]
        have hne : ∀ p q, p < q → q ≤ j + 1 → block n p q ≠ ∅ := by
          intro p q h1 h2 h
          have : (⟨p, by omega⟩ : Fin n) ∈ block n p q := by simp [h1]
          rw [h] at this; simp at this
        have hun : ∀ p, block n p (j + 1) ≠ univ := by
          intro p h
          have : (⟨j + 1, hj⟩ : Fin n) ∈ block n p (j + 1) := h ▸ mem_univ _
          rw [mem_block] at this
          simp at this
        have tri : ∀ p p', p < p' → p' < j + 1 → f (block n p p') ≠ f (block n p' (j + 1)) →
            f (block n p (j + 1)) = f (block n p p') ∨ f (block n p (j + 1)) = f (block n p' (j + 1)) := by
          intro p p' hp hp' hne'
          have hu : block n p p' ∪ block n p' (j + 1) = block n p (j + 1) := by
            ext x; simp only [mem_union, mem_block]; omega
          have hd : Disjoint (block n p p') (block n p' (j + 1)) := by
            rw [Finset.disjoint_left]; intro x hx hx'
            rw [mem_block] at hx hx'; omega
          have := hf.tri _ _ (hne p p' hp (by omega)) (hne p' (j + 1) hp' le_rfl) hd
            (by rw [hu]; exact hun p) hne'
          rwa [hu] at this
        have hin : ∀ p p', p < p' → p' ≤ j → f (block n p p') ≠ d := fun p p' a1 a2 a3 =>
          hd2 (mem_blockColours.2 ⟨p, p', a1, a2, a3⟩)
        rcases lt_trichotomy p y with h | h | h
        · refine hχ p y h (by omega) ?_
          by_contra h'
          have h6 := tri p y h hy (by rw [hyd]; exact hin p y h (by omega))
          rw [h3, hyd] at h6
          rcases h6 with h6 | h6
          · exact h' h6.symm
          · exact hcd h6
        · subst h; exact absurd (h3.symm.trans hyd) hcd
        · refine (hχ y p h (by omega) ?_).symm
          by_contra h'
          have h6 := tri y p h h1 (by rw [h3]; exact h')
          rw [h3, hyd] at h6
          rcases h6 with h6 | h6
          · exact hin y p h (by omega) h6.symm
          · exact hcd h6.symm
      · have hp : p ≠ j + 1 := by omega
        simp only [hp, hqj, ite_false]
        exact hχ p q h1 (by omega) h3

/-- For an odd number of points of one colour there is one colour less. -/
lemma card_arc_colours_odd {k : ℕ} {f : Finset (Fin (2 * k + 1)) → ℕ} (hf : Good f) (hk : 1 ≤ k)
    {α : ℕ} (hα : ∀ x, f {x} = α) (J : Finset ℕ) (A : ℕ → Finset (Fin (2 * k + 1)))
    (h : ∀ i ∈ J, IsArc (A i) ∧ A i ≠ ∅ ∧ A i ≠ univ ∧ f (A i) = i) : J.card ≤ 2 * k - 1 := by
  have h1 : J ⊆ blockColours f (2 * k) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := h i hi
    rw [← h4]
    exact arc_colour hf h1 h2 h3
  by_contra hcon
  have h2 := card_le_card h1
  obtain ⟨χ, hχ⟩ := blockColours_bipartite hf α (2 * k) (by omega) (by omega)
  have hs : ∀ p, p < 2 * k → χ p ≠ χ (p + 1) := by
    intro p hp
    refine hχ p (p + 1) (by omega) (by omega) ?_
    rw [← hα ⟨p, by omega⟩]
    congr 1
    ext x; rw [mem_block, mem_singleton, Fin.ext_iff]; simp only; omega
  have ha : ∀ i, 2 * i ≤ 2 * k → χ (2 * i) = χ 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have e1 := ih (by omega)
      have e2 := hs (2 * i) (by omega)
      have e3 := hs (2 * i + 1) (by omega)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, ← e1]
      revert e2 e3
      cases χ (2 * i) <;> cases χ (2 * i + 1) <;> cases χ (2 * i + 1 + 1) <;> simp
  refine hχ 0 (2 * k) (by omega) le_rfl ?_ (ha k le_rfl).symm
  have hl : ({(⟨2 * k, by omega⟩ : Fin (2 * k + 1))} : Finset (Fin (2 * k + 1)))ᶜ = block (2 * k + 1) 0 (2 * k) := by
    ext x; have := x.2
    rw [mem_compl, mem_block, mem_singleton, Fin.ext_iff]; simp only; omega
  rw [← hl, hf.compl _ (singleton_ne_empty _), hα]
  intro h'
  have := congrArg card h'
  rw [card_singleton, card_univ, Fintype.card_fin] at this
  omega

end ArStar
