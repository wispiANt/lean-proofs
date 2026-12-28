module

public import Joined.ProtectedCompletion
public import Joined.ProtectedTargetCast

@[expose] public section

open Finset Window

namespace WindowRanks

open Classical in
/-- A regular protected-label arrangement completes at rank zero once
its inside trim, padding and uncovered-label budgets fit. -/
theorem complete_protected_arrangement (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved h trim : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        let b := shiftedSplit a K moved
        let q := a.r-h
        ∀ X Y : Fin h → RowPair b.m b.N,
          0 < q → 0 < K → 0 < b.g →
          (∀ i, rankPairRow b hm (X i) ∈ D) →
          let Z := pairTargetUnion Y
          let V := complementInside b hm Z
          let U := complementOutside b hm Z
          let E := complementAccepted b hm Z D K b.g
          let S := V.powersetCard K ×ˢ U.powersetCard b.g
          V.card = q*K+trim → U.card ≤ q*b.g →
          40*τ*(V.card : ℝ) ≤ (trim : ℝ)*K →
          (trim : ℝ)+∑ i : Fin h, (((rankPairRow b hm (Y i) \ rankPairRow b hm (X i)).card : ℕ) : ℝ) < a.t →
          ∀ y ∈ U, (∀ z ∈ U, y ≤ z) → b.g ≤ (U.erase y).card →
            density (S.filter (fun X => y ∉ X.2)) (· ∉ E) + (b.g : ℝ)/U.card ≤ τ →
            a₀ ≤ density (S.filter (fun X => y ∈ X.2)) (· ∈ E) → False := by
  classical
  obtain ⟨τ,hτ,hτsmall,H⟩ := complete_central_targets a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved h trim D hm hD hAd b q X Y hq hK hg hX Z V U E S hV hU htrim hLoss
    y hy hMin hVol hAvoid hTag
  have hK₀ : K ≤ V.card := (Nat.le_mul_of_pos_left _ hq).trans (by rw [hV]; exact Nat.le_add_right ..)
  have hV₀ : b.g ≤ U.card := hVol.trans card_erase_le
  have hMiss : density S (· ∉ E) ≤ τ := by
    have h := restore_protected_right_density V U K b.g y hy hK₀ hVol (· ∉ E)
    linarith only [(le_abs_self _).trans h,hAvoid]
  have hLink (z : ℕ) (hz : z ∈ U) : a₀ ≤ density (S.filter (fun X => z ∈ X.2)) (· ∈ E) :=
    hTag.trans (product_right_link_mono V U K b.g E (complement_right_shift b hm Z D hD K b.g)
      (fun X Y h => (mem_powersetCard.mp (mem_product.mp (mem_filter.mp h).1).2).2)
      y z hy hz (hMin z hz))
  have hLast : trim+∑ i, (rankPairRow b hm (Y i) \ rankPairRow b hm (X i)).card < a.t := by
    exact_mod_cast hLoss
  exact H a K moved h trim D hm hD hAd X Y hq hK hg hX hV hV₀ hU htrim hMiss hLink hLast

end WindowRanks
