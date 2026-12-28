module

public import Joined.EntropyEvent
public import Joined.PoolPrescribed
public import Joined.PrescribedArrangementSizes
public import Joined.ProtectedArrangementChoice

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
/-- Prescribe disjoint targets in the reduced ground set, retaining an
accepted source for every target. The two regularity constraints can
have different sample sizes because only one contains the protected
label after it is restored. -/
theorem prescribed_protected_targets :
    ∃ (R₀ : ℕ) (C : ℝ), 1 < R₀ ∧ 0 < C ∧
      ∀ (m n h k l u v k' c d R : ℕ) (E D₀ D₁ : Finset (RowPair m n))
        (B δ₀ δ₁ Q : ℝ),
        R₀ ≤ R → 0 < h → R*k ≤ u → R*l ≤ v → h*u ≤ m → h*v ≤ n →
        h*k+k' ≤ m → h*l+c ≤ n → h*l+d ≤ n → 0 ≤ B → 0 < Q →
        let S := productSlice m n k l
        E ⊆ S → E.Nonempty →
        (h : ℝ)*(C*(1 + (-Real.log ((E.card : ℝ)/S.card))/Real.log R)) ≤ Q/4 →
        (h : ℝ)*(5*(-Real.log ((E.card : ℝ)/S.card))) ≤ B →
        density (productSlice m n k' c) (· ∉ D₀) +
          2*Real.sqrt (max ((k' : ℝ)/(m-h*k : ℕ)) ((c : ℝ)/(n-h*l : ℕ))*
            ((B+1)/(1/4)-Real.log (1/4))) < δ₀ →
        density (productSlice m n k' d) (· ∉ D₁) +
          2*Real.sqrt (max ((k' : ℝ)/(m-h*k : ℕ)) ((d : ℝ)/(n-h*l : ℕ))*
            ((B+1)/(1/4)-Real.log (1/4))) < δ₁ →
        ∃ X Y : Fin h → RowPair m n,
          (∀ i, X i ∈ E ∧ Y i ∈ S) ∧
          (∀ i j, i ≠ j → PartDisjoint (Y i) (Y j)) ∧
          (∑ i : Fin h, ((((Y i).1 \ (X i).1).card : ℝ) + (((Y i).2 \ (X i).2).card : ℝ))) ≤ Q ∧
          density ((productSlice m n k' c).filter (PartDisjoint (pairTargetUnion Y))) (· ∉ D₀) < δ₀ ∧
          density ((productSlice m n k' d).filter (PartDisjoint (pairTargetUnion Y))) (· ∉ D₁) < δ₁ := by
  classical
  obtain ⟨R₀,C,hR₀,hC,_,hPrescribe⟩ := prescribe_pool
  refine ⟨R₀,2*C,hR₀,by positivity,?_⟩
  intro m n h k l u v k' c d R E D₀ D₁ B δ₀ δ₁ Q hR hh hku hlv hU hV hk hc hd hB hQ
    S hE hne hLoss hCost h₀ h₁
  let p (X : RowPair m n) := if X ∈ E then (E.card : ℝ)⁻¹ else 0
  have hp : IsFiniteLaw S p := by
    refine ⟨fun X _ => by unfold p; split_ifs <;> positivity,?_⟩
    unfold p
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hE,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hne.card_ne_zero)
  have hCostEq : cost S p = -Real.log ((E.card : ℝ)/S.card) := cost_uniform_event hE hne
  have hR' : 1 ≤ R := hR₀.le.trans hR
  have hku' : k ≤ u := by
    exact (Nat.le_mul_of_pos_left _ (show 0 < R by omega)).trans hku
  have hlv' : l ≤ v := by
    exact (Nat.le_mul_of_pos_left _ (show 0 < R by omega)).trans hlv
  have hPres := hPrescribe m n k l u v R hR hku hlv
    ((Nat.le_mul_of_pos_left _ hh).trans hU) ((Nat.le_mul_of_pos_left _ hh).trans hV) p hp
  obtain ⟨T,w,hw,hSupp,hDis,hMean,hMap,_,hEntropy⟩ :=
    prescribed_arrangement_on_sizes m n h k l u v p R (2*C) hku' hlv' hU hV hh hPres
  let f (Z : Fin h → (RowPair m n × RowPair m n)) := pairTargetUnion (fun i => (Z i).2)
  let loss (Z : Fin h → (RowPair m n × RowPair m n)) :=
    ∑ i, (((((Z i).1.1 \ (Z i).2.1).card : ℝ)) + ((((Z i).1.2 \ (Z i).2.2).card : ℝ)))
  have hL (Z : Fin h → (RowPair m n × RowPair m n)) (hz : Z ∈ T) : 0 ≤ loss Z :=
    sum_nonneg (fun _ _ => by positivity)
  obtain ⟨Z,hZ,hLZ,hD₀,hD₁⟩ := choose_regular_arrangement T w loss f hw hL hMap hk hc hd
    D₀ D₁ B δ₀ δ₁ Q hB hQ (hMean.trans (hCostEq.symm ▸ hLoss))
    (hEntropy.trans (hCostEq.symm ▸ hCost)) h₀ h₁
  refine ⟨fun i => (Z i).1,fun i => (Z i).2,?_,hDis Z hZ,?_,hD₀,hD₁⟩
  · intro i
    obtain ⟨_,h₂,h₃⟩ := hSupp Z hZ i
    have he : (Z i).1 ∈ E := by
      by_contra H
      simp [p,H] at h₃
    exact ⟨he,h₂⟩
  · apply Eq.trans_le _ hLZ
    apply sum_congr rfl
    intro i _
    obtain ⟨hX,hY,_⟩ := hSupp Z hZ i
    have hI : (Z i).1.1.card = (Z i).2.1.card :=
      ((mem_powersetCard.mp (mem_product.mp hX).1).2).trans
        ((mem_powersetCard.mp (mem_product.mp hY).1).2).symm
    have hO : (Z i).1.2.card = (Z i).2.2.card :=
      ((mem_powersetCard.mp (mem_product.mp hX).2).2).trans
        ((mem_powersetCard.mp (mem_product.mp hY).2).2).symm
    have hsame {n : ℕ} {A B : Row n} (h : A.card = B.card) :
        (B \ A).card = (A \ B).card := by rw [card_sdiff,card_sdiff,inter_comm B A,h]
    rw [hsame hI,hsame hO]

end WindowRanks
