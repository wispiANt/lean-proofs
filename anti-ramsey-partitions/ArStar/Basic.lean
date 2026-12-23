module

public import ArStar.Defs

@[expose] public section

/-! Colourings without a rainbow partition, in terms of pairs and triples. -/

namespace ArStar

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Proper nonempty subsets. -/
def proper (W : Type*) [Fintype W] [DecidableEq W] : Finset (Finset W) :=
  univ.filter fun S => S ≠ ∅ ∧ S ≠ univ

@[simp] lemma mem_proper {S : Finset W} : S ∈ proper W ↔ S ≠ ∅ ∧ S ≠ univ := by simp [proper]

/-- No rainbow partition into two or three parts. -/
structure Good (f : Finset W → ℕ) : Prop where
  compl : ∀ S : Finset W, S ≠ ∅ → S ≠ univ → f Sᶜ = f S
  tri : ∀ A D : Finset W, A ≠ ∅ → D ≠ ∅ → Disjoint A D → A ∪ D ≠ univ → f A ≠ f D →
    f (A ∪ D) = f A ∨ f (A ∪ D) = f D

/-- Colours in use. -/
def colours (f : Finset W → ℕ) : Finset ℕ := (proper W).image f

lemma mem_colours {f : Finset W → ℕ} {i : ℕ} :
    i ∈ colours f ↔ ∃ S : Finset W, S ≠ ∅ ∧ S ≠ univ ∧ f S = i := by
  simp [colours, and_assoc]

/-- The claimed bound for ground sets with `r` points. -/
def Bound (r : ℕ) : Prop :=
  ∀ f : Finset (Fin r) → ℕ, Good f → (colours f).card ≤ (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2)

lemma good_of_not_rainbow {r : ℕ} {f : Finset (Fin r) → ℕ} (h : ¬ HasRainbowPartition f) :
    Good f := by
  constructor
  · intro S h0 h1
    by_contra hne
    have hc0 : Sᶜ ≠ ∅ := by simpa [compl_eq_empty_iff] using h1
    have hSc : S ≠ Sᶜ := fun h => hne (by rw [← h])
    refine h ⟨⟨{S, Sᶜ}, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [supIndep_iff_pairwiseDisjoint]
      intro A hA B hB hAB
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hAB
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hAB
    · simp
    · simp [h0.symm, hc0.symm, bot_eq_empty]
    · simp [card_pair hSc]
    · intro A hA B hB hAB
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · rfl
      · exact absurd hAB.symm hne
      · exact absurd hAB hne
      · rfl
  · intro A D hA0 hD0 hd hu hne
    by_contra hcon
    push Not at hcon
    set E := (A ∪ D)ᶜ with hE
    have hE0 : E ≠ ∅ := fun h => hu ((compl_eq_empty_iff _).1 h)
    have hAE : Disjoint A E := disjoint_compl_right.mono_left subset_union_left
    have hDE : Disjoint D E := disjoint_compl_right.mono_left subset_union_right
    -- the pair case gives the colour of the complement
    by_cases hfE : f E = f (A ∪ D)
    · have h1 : f A ≠ f E := by rw [hfE]; exact hcon.1.symm
      have h2 : f D ≠ f E := by rw [hfE]; exact hcon.2.symm
      have nAD : A ≠ D := fun h => hne (by rw [h])
      have nAE : A ≠ E := fun h => h1 (by rw [← h])
      have nDE : D ≠ E := fun h => h2 (by rw [← h])
      refine h ⟨⟨{A, D, E}, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hXY
          | exact hd
          | exact hd.symm
          | exact hAE
          | exact hAE.symm
          | exact hDE
          | exact hDE.symm
      · ext x; simp [hE]; tauto
      · simp [hA0.symm, hD0.symm, hE0.symm, bot_eq_empty]
      · rw [card_insert_of_notMem (by simp [nAD, nAE]), card_pair nDE]; norm_num
      · intro X hX Y hY hXY
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
          first
          | rfl
          | exact absurd hXY hne
          | exact absurd hXY.symm hne
          | exact absurd hXY h1
          | exact absurd hXY.symm h1
          | exact absurd hXY h2
          | exact absurd hXY.symm h2
    · -- two parts already rainbow
      have hAD0 : A ∪ D ≠ ∅ := by
        intro h; exact hA0 (union_eq_empty.1 h).1
      have hS : A ∪ D ≠ E := fun h => hfE (by rw [← h])
      refine h ⟨⟨{A ∪ D, E}, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hXY
        · exact disjoint_compl_right
        · exact disjoint_compl_left
        · exact absurd rfl hXY
      · ext x; simp [hE]; tauto
      · simp only [bot_eq_empty, mem_insert, mem_singleton, not_or]
        exact ⟨hAD0.symm, hE0.symm⟩
      · simp [card_pair hS]
      · intro X hX Y hY hXY
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · rfl
        · exact absurd hXY.symm hfE
        · exact absurd hXY hfE
        · rfl

lemma numColours_eq {r : ℕ} (f : Finset (Fin r) → ℕ) : numColours f = (colours f).card := by
  rfl

lemma arStar_le_of_bound {r : ℕ} (h : Bound r) :
    arStar r ≤ (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) := by
  unfold arStar
  rcases Set.eq_empty_or_nonempty
    {n | ∃ f : Finset (Fin r) → ℕ, ¬ HasRainbowPartition f ∧ numColours f = n} with he | hne
  · rw [he]; simp
  · refine csSup_le hne ?_
    rintro n ⟨f, hf, rfl⟩
    rw [numColours_eq]
    exact h f (good_of_not_rainbow hf)

/-- Transport of the bound to an arbitrary ground set. -/
lemma Bound.apply {r : ℕ} (h : Bound r) (hW : Fintype.card W = r) {f : Finset W → ℕ}
    (hf : Good f) : (colours f).card ≤ (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) := by
  classical
  let e : Fin r ≃ W := (Fintype.equivFinOfCardEq hW).symm
  let g : Finset (Fin r) → ℕ := fun S => f (S.map e.toEmbedding)
  have hu : (univ : Finset (Fin r)).map e.toEmbedding = univ := by simp
  have hne : ∀ S : Finset (Fin r), S ≠ univ → S.map e.toEmbedding ≠ univ := by
    intro S hS h; apply hS; apply Finset.map_injective e.toEmbedding; rw [h, hu]
  have hg : Good g := by
    constructor
    · intro S h0 h1
      have : (Sᶜ).map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
        ext x; simp
      simp only [g, this]
      exact hf.compl _ (by simpa using h0) (hne S h1)
    · intro A D hA hD hd hu' hne'
      simp only [g, map_union] at *
      refine hf.tri _ _ (by simpa using hA) (by simpa using hD) (by simpa using hd) ?_ hne'
      rw [← map_union]; exact hne _ hu'
  have : colours f = colours g := by
    ext i
    simp only [mem_colours]
    constructor
    · rintro ⟨S, h0, h1, rfl⟩
      have hS : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
        ext x; simp
      refine ⟨S.map e.symm.toEmbedding, by simpa using h0, ?_, by simp only [g, hS]⟩
      intro h; apply h1; rw [← hS, h, hu]
    · rintro ⟨S, h0, h1, rfl⟩
      exact ⟨S.map e.toEmbedding, by simpa using h0, hne S h1, rfl⟩
  rw [this]
  exact h g hg

end ArStar
