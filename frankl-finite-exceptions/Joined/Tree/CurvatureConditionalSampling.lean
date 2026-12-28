module

public import Joined.Tree.CurvatureNormal
public import Joined.Tree.CurvatureThirdMoment
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- In each part of a conditional sample, increasing relabeling
represents the uniform slice of the available labels exactly. -/
theorem conditional_product_relabel {q : ℕ} (n k : Fin q → ℕ)
    (H : (i : Fin q) → Type) [∀ i, DecidableEq (H i)]
    (e : (i : Fin q) → Fin (n i) ↪ H i)
    (f : ((i : Fin q) → Finset (H i)) → ℝ) :
    expectation (Fintype.piFinset (fun i => slice (n i) (k i))) (fun X => f (fun i => (X i).map (e i))) =
      expectation (Fintype.piFinset (fun i => (univ.map (e i)).powersetCard (k i))) f := by
  unfold expectation
  simp only [← expect_eq_sum_div_card]
  let g (X : (i : Fin q) → Row (n i)) (i : Fin q) := (X i).map (e i)
  refine expect_nbij g ?_ (fun _ _ => rfl) ?_ ?_
  · intro X hX
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [powersetCard_map]
    exact mem_map.mpr ⟨X i,Fintype.mem_piFinset.mp hX i,rfl⟩
  · intro X _ Y _ he
    funext i
    exact (map_injective (e i)) (congrFun he i)
  · intro Y hY
    have h (i : Fin q) : ∃ X ∈ slice (n i) (k i), X.map (e i) = Y i := by
      have h' := Fintype.mem_piFinset.mp hY i
      rw [powersetCard_map] at h'
      exact mem_map.mp h'
    choose X hX he using h
    exact ⟨X,Fintype.mem_piFinset.mpr hX,funext he⟩

/-- The exact mean of the partner's score given the first row, for
independent finite parts. The finite population correction is
retained separately in every part. -/
theorem curvature_disjoint_partner_score_mean {q : ℕ} (n k : Fin q → ℕ)
    (c : (i : Fin q) → Fin (n i) → ℝ) (U : (i : Fin q) → Row (n i))
    (hU : ∀ i, U i ∈ slice (n i) (k i))
    (hc : ∀ i, Centered (c i)) (hk : ∀ i, 2*k i ≤ n i) :
    let A (i : Fin q) := (univ : Row (n i)) \ U i
    let S := Fintype.piFinset (fun i => (A i).powersetCard (k i))
    expectation S (fun X => ∑ i, score (c i) (X i)) =
      -∑ i, ((k i : ℝ)/(n i-k i : ℕ))*score (c i) (U i) := by
  intro A S
  have hcard (i : Fin q) : (A i).card = n i-k i := by
    simp only [A,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp (hU i)).2]
  have hf (i : Fin q) : k i ≤ (A i).card := by
    rw [hcard]
    have := hk i
    omega
  have hs (i : Fin q) : ((A i).powersetCard (k i)).Nonempty := powersetCard_nonempty.mpr (hf i)
  let T (i : Fin q) := (A i).powersetCard (k i)
  have hp (i : Fin q) :
      smean (A i) (k i) (score (c i)) = -(((k i : ℝ)/(n i-k i : ℕ))*score (c i) (U i)) := by
    have he := conditional_disjoint_score_mean (univ : Row (n i)) (U i)
      (subset_univ _) (k i) (hf i) (c i) (hc i)
    change (smean (A i) (k i) (fun X => ∑ x ∈ X, c i x)) = _
    simpa only [A,score,neg_mul,card_univ,Fintype.card_fin,(mem_powersetCard.mp (hU i)).2] using he
  unfold expectation
  rw [← expect_eq_sum_div_card,expect_sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  let R (X : (j : Fin q) → Row (n j)) (Y : Row (n i)) := X i = Y
  have hleft (X : (j : Fin q) → Row (n j)) (hX : X ∈ S) : (T i).filter (R X) = {X i} := by
    have hi : X i ∈ T i := Fintype.mem_piFinset.mp hX i
    ext Y
    simp only [mem_filter,mem_singleton,R]
    exact ⟨fun h => h.2.symm,fun h => ⟨h ▸ hi,h.symm⟩⟩
  have hright (Y : Row (n i)) (hY : Y ∈ T i) :
      (S.filter (fun X => R X Y)).card = ∏ j ∈ univ.erase i, (T j).card :=
    Fintype.card_filter_piFinset_eq_of_mem T i hY
  have hpos : 0 < ∏ j ∈ univ.erase i, (T j).card :=
    prod_pos fun j _ => card_pos.mpr (hs j)
  have he := expect_regular_incidence S (T i) R
    (fun X hX => (congrArg card (hleft X hX)).trans (card_singleton _))
    hright (fun _ Y => score (c i) Y)
  have he₁ :
      (𝔼 X ∈ S, 𝔼 Y ∈ (T i).filter (R X), score (c i) Y) =
        𝔼 X ∈ S, score (c i) (X i) := by
    exact expect_congr rfl fun X hX => by rw [hleft X hX,expect_singleton]
  have he₂ :
      (𝔼 Y ∈ T i, 𝔼 X ∈ S.filter (fun X => R X Y), score (c i) Y) =
        𝔼 Y ∈ T i, score (c i) Y := by
    refine expect_congr rfl fun Y hY => ?_
    rw [expect_const (card_pos.mp ((hright Y hY).symm ▸ hpos))]
  rw [he₁,he₂] at he
  exact he.trans (hp i)

end WindowTree
