module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

universe u

variable {α : Type u} [decAlpha : DecidableEq α]

open Classical in
/-- The family of points whose exchange ball of radius j is contained in D. -/
noncomputable def sliceInterior (I : Finset α) (k j : ℕ)
    (D : Finset (Finset α)) : Finset (Finset α) :=
  (I.powersetCard k).filter fun X =>
    ∀ Y ∈ I.powersetCard k, (X \ Y).card ≤ j → Y ∈ D

/-- Counting form of the single-label conditional density estimate in §2.10(1). -/
theorem interior_link_count {I : Finset α} {k : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ I.powersetCard k) {i : α} (_hi : i ∈ I) :
    I.card * ((sliceInterior I k 1 D).filter (i ∈ ·)).card ≤ k * D.card := by
  classical
  let G := (sliceInterior I k 1 D).filter (i ∈ ·)
  let S := G.sigma (fun X => I \ X)
  let D₀ := D.filter (i ∉ ·)
  let D₁ := D.filter (i ∈ ·)
  let T := D₀.sigma id
  let f (a : Σ X : Finset α, α) : Σ X : Finset α, α :=
    ⟨insert a.2 (a.1.erase i), a.2⟩
  have hG {X : Finset α} (hX : X ∈ G) :
      X ⊆ I ∧ X.card = k ∧ i ∈ X ∧
        ∀ Y ∈ I.powersetCard k, (X \ Y).card ≤ 1 → Y ∈ D := by
    have hx := mem_filter.mp hX
    have h := mem_filter.mp (show X ∈ sliceInterior I k 1 D from hx.1)
    have hh := mem_powersetCard.mp h.1
    exact ⟨hh.1,hh.2,hx.2,h.2⟩
  have hGD : G ⊆ D₁ := by
    intro X hX
    obtain ⟨hXI,hXk,hXi,hXball⟩ := hG hX
    refine mem_filter.mpr ⟨hXball X (mem_powersetCard.mpr ⟨hXI,hXk⟩) ?_, hXi⟩
    simp
  have hmaps : Set.MapsTo f S T := by
    intro a ha
    obtain ⟨X,y⟩ := a
    obtain ⟨hX,hy⟩ := mem_sigma.mp ha
    obtain ⟨hXI,hXk,hXi,hXball⟩ := hG hX
    have hy' := mem_sdiff.mp hy
    let Y := insert y (X.erase i)
    have hyi : y ≠ i := fun h => hy'.2 (h ▸ hXi)
    have hYi : i ∉ Y := by simp [Y,hyi.symm]
    have hY : Y ∈ I.powersetCard k := by
      refine mem_powersetCard.mpr
        ⟨insert_subset hy'.1 ((erase_subset _ _).trans hXI), ?_⟩
      have hh := card_pos.mpr ⟨i,hXi⟩
      change (insert y (X.erase i)).card = k
      rw [card_insert_of_notMem (fun h => hy'.2 (mem_of_mem_erase h)), card_erase_of_mem hXi,hXk]
      omega
    have hd : (X \ Y).card ≤ 1 := by
      have hh : X \ Y ⊆ {i} := by
        intro x hx
        rw [mem_singleton]
        by_contra hx'
        exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_erase.mpr ⟨hx',(mem_sdiff.mp hx).1⟩))
      simpa using card_le_card hh
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hXball Y hY hd,hYi⟩,mem_insert_self _ _⟩
  have hinj : (S : Set (Σ X : Finset α, α)).InjOn f := by
    intro a ha b hb hab
    have hrec (p : Σ X : Finset α, α) (hp : p ∈ S) :
        insert i ((f p).1.erase (f p).2) = p.1 := by
      obtain ⟨X,y⟩ := p
      obtain ⟨hX,hy⟩ := mem_sigma.mp hp
      have hXi := (hG hX).2.2.1
      have hy' := (mem_sdiff.mp hy).2
      change insert i ((insert y (X.erase i)).erase y) = X
      have he : (insert y (X.erase i)).erase y = X.erase i := by
        ext x
        by_cases hxy : x = y
        · subst x
          simp [show y ∉ X.erase i from fun h => hy' (mem_of_mem_erase h)]
        · simp [hxy]
      rw [he, insert_erase hXi]
    have h₁ := hrec a ha
    have h₂ := hrec b hb
    rw [hab] at h₁
    cases a
    cases b
    simp only [f, Sigma.mk.inj_iff, heq_iff_eq] at hab ⊢
    exact ⟨h₁.symm.trans h₂,hab.2⟩
  have hcast := card_le_card_of_injOn f hmaps hinj
  have hS : S.card = G.card * (I.card - k) := by
    unfold S
    rw [card_sigma]
    have he : ∀ X ∈ G, (I \ X).card = I.card - k := fun X hx => by
      rw [card_sdiff_of_subset (hG hx).1, (hG hx).2.1]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hT : T.card = D₀.card * k := by
    unfold T
    rw [card_sigma]
    have hh : ∀ Y ∈ D₀, (id Y).card = k := fun Y hy =>
      (mem_powersetCard.mp (hD (mem_filter.mp hy).1)).2
    rw [sum_congr rfl hh, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hS,hT] at hcast
  have hsplit : D₁.card + D₀.card = D.card := card_filter_add_card_filter_not _
  have hG₁ := card_le_card hGD
  by_cases hG0 : G.card = 0
  · change I.card * G.card ≤ _
    simp [hG0]
  have hkI : k ≤ I.card := by
    obtain ⟨X,hX⟩ := card_pos.mp (Nat.pos_of_ne_zero hG0)
    exact (hG hX).2.1 ▸ card_le_card (hG hX).1
  change I.card * G.card ≤ k * D.card
  have he : I.card = (I.card - k) + k := by omega
  calc
    _ = (I.card - k) * G.card + k * G.card := by rw [← add_mul, ← he]
    _ ≤ D₀.card * k + k * D₁.card := add_le_add (by simpa [Nat.mul_comm] using hcast)
      (Nat.mul_le_mul_left _ hG₁)
    _ = _ := by rw [Nat.mul_comm D₀.card k, ← Nat.mul_add, add_comm D₀.card D₁.card, hsplit]

end WindowSlices
