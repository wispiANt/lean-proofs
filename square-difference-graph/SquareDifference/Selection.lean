module

public import Mathlib
public import SquareDifference.Deletion

@[expose] public section

/-!
# Selection

Select a sample `A ∈ U.powersetCard (2*k*s)` that is good (no independent `s`-set) and contains at
most `k*s` short-cycle supports, then apply `Alweiss.delete_short` to the supports inside `A`.
Deterministic counting: the two input counts (`P.card < 2 * Good.card` and the support budget) are
hypotheses; no density or cycle estimate on the host graph is proved here.
Main result: `Alweiss.select_delete`.
-/

namespace Alweiss

open Finset

/-- Number of `r`-subsets of `U` containing a given `S ⊆ U`; zero when `r < S.card`. -/
def ways (U : Finset ℤ) (r : ℕ) (S : Finset ℤ) : ℕ :=
  if r < S.card then 0 else Nat.choose (U.card - S.card) (r - S.card)

/-- Inclusion count: the `r`-subsets of `U` that contain `S ⊆ U` number `ways U r S`.
Bijection `A ↦ A \ S` onto `(U \ S).powersetCard (r - S.card)`, inverse `T ↦ T ∪ S`. -/
theorem card_filter_superset (U S : Finset ℤ) (r : ℕ) (hSU : S ⊆ U) :
    ((U.powersetCard r).filter (fun A => S ⊆ A)).card = ways U r S := by
  classical
  unfold ways
  split_ifs with hr
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hSA
    rw [Finset.mem_powersetCard] at hA
    have := Finset.card_le_card hSA
    omega
  · have hsd : (U \ S).card = U.card - S.card := by
      have := Finset.card_sdiff_add_card_eq_card hSU
      omega
    rw [← hsd, ← Finset.card_powersetCard]
    apply Finset.card_nbij' (fun A => A \ S) (fun T => T ∪ S)
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hA ⊢
      refine ⟨Finset.sdiff_subset_sdiff hA.1.1 le_rfl, ?_⟩
      have := Finset.card_sdiff_add_card_eq_card hA.2
      omega
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hT ⊢
      have hdisj : Disjoint T S := by
        rw [Finset.disjoint_left]
        intro x hxT hxS
        exact (Finset.mem_sdiff.1 (hT.1 hxT)).2 hxS
      refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hSU, ?_⟩,
        Finset.subset_union_right⟩
      have := Finset.card_union_add_card_inter T S
      rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty] at this
      omega
    · intro A hA
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hA
      exact Finset.sdiff_union_of_subset hA.2
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · exact absurd hx hxS
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hT.1 hx)).2⟩

/-- Double count of (sample, support) incidences. -/
theorem sum_card_filter_subset (P F : Finset (Finset ℤ)) :
    ∑ A ∈ P, (F.filter (fun S => S ⊆ A)).card =
      ∑ S ∈ F, (P.filter (fun A => S ⊆ A)).card := by
  classical
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Total incidences over all `r`-samples equal the sum of the inclusion counts. -/
theorem sum_supports_eq_ways (U : Finset ℤ) (F : Finset (Finset ℤ)) (r : ℕ)
    (hFU : ∀ S ∈ F, S ⊆ U) :
    ∑ A ∈ U.powersetCard r, (F.filter (fun S => S ⊆ A)).card = ∑ S ∈ F, ways U r S := by
  rw [sum_card_filter_subset]
  exact Finset.sum_congr rfl fun S hS => card_filter_superset U S r (hFU S hS)

/-- Selection: some good sample contains at most `m` supports, if the good samples are more than
half of `P` and twice the incidence total is at most `m * P.card`. -/
theorem exists_good_sparse (P Good F : Finset (Finset ℤ)) (m : ℕ) (hm : 0 < m)
    (hGood : Good ⊆ P) (hhalf : P.card < 2 * Good.card)
    (hbud : 2 * (∑ A ∈ P, (F.filter (fun S => S ⊆ A)).card) ≤ m * P.card) :
    ∃ A ∈ Good, (F.filter (fun S => S ⊆ A)).card ≤ m := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hlow : Good.card * (m + 1) ≤ ∑ A ∈ Good, (F.filter (fun S => S ⊆ A)).card := by
    have := Finset.card_nsmul_le_sum Good (fun A => (F.filter (fun S => S ⊆ A)).card) (m + 1)
      (fun A hA => hcon A hA)
    simpa [smul_eq_mul] using this
  have hsub : ∑ A ∈ Good, (F.filter (fun S => S ⊆ A)).card ≤
      ∑ A ∈ P, (F.filter (fun S => S ⊆ A)).card :=
    Finset.sum_le_sum_of_subset hGood
  have hlt : m * P.card < m * (2 * Good.card) := by nlinarith
  nlinarith

/-- Main result: choose a good sample with few supports and delete. -/
theorem select_delete (G : SimpleGraph ℤ) (U : Finset ℤ) (F Good : Finset (Finset ℤ)) (k g s : ℕ)
    (hk : 3 ≤ k) (hg : 3 ≤ g) (hs : 1 ≤ s) (_hU : 2 * k * s ≤ U.card)
    (hGood : Good ⊆ U.powersetCard (2 * k * s))
    (hFne : ∀ S ∈ F, S.Nonempty) (hFU : ∀ S ∈ F, S ⊆ U)
    (hcyc : ∀ (v : ℤ) (c : G.Walk v v), c.IsCycle → c.length ≤ g →
      (∀ x ∈ c.support, x ∈ U) → c.support.toFinset ∈ F)
    (hind : ∀ A ∈ Good, ∀ B ⊆ A, s ≤ B.card → ∃ x ∈ B, ∃ y ∈ B, G.Adj x y)
    (hhalf : (U.powersetCard (2 * k * s)).card < 2 * Good.card)
    (hbud : 2 * (∑ S ∈ F, ways U (2 * k * s) S) ≤ (k * s) * (U.powersetCard (2 * k * s)).card) :
    ∃ X : Finset ℤ, X ⊆ U ∧ k * s ≤ X.card ∧
      ¬ (G.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (G.induce (↑X : Set ℤ)).Walk v v), c.IsCycle → g < c.length := by
  classical
  rw [← sum_supports_eq_ways U F _ hFU] at hbud
  have hm : 0 < k * s := Nat.mul_pos (by omega) (by omega)
  obtain ⟨A, hAG, hAF⟩ := exists_good_sparse _ Good F (k * s) hm hGood hhalf hbud
  have hAP := Finset.mem_powersetCard.1 (hGood hAG)
  -- every short cycle inside `A` is inside `U`, so its support is in `F`, and it lies in `A`
  have hcycA : ∀ (v : ℤ) (c : G.Walk v v), c.IsCycle → c.length ≤ g →
      (∀ x ∈ c.support, x ∈ A) → c.support.toFinset ∈ F.filter (fun S => S ⊆ A) := by
    intro v c hc hlen hA
    rw [Finset.mem_filter]
    exact ⟨hcyc v c hc hlen (fun x hx => hAP.1 (hA x hx)),
      fun x hx => hA x (List.mem_toFinset.1 hx)⟩
  obtain ⟨X, hXA, hX⟩ := delete_short G A (F.filter (fun S => S ⊆ A)) k g s hk hg hs hAP.2 hAF
    (fun S hS => hFne S (Finset.mem_filter.1 hS).1) (fun S hS => (Finset.mem_filter.1 hS).2)
    hcycA (hind A hAG)
  exact ⟨X, hXA.trans hAP.1, hX⟩

end Alweiss
