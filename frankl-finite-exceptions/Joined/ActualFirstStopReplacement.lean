module

public import Joined.ActualFirstStopDisintegration
public import Joined.FirstStopLabelKernel
public import Joined.FirstStopReplacementDisintegration
public import Joined.PairFieldCoupling

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A single term of the actual first-stop error is controlled by its
disjoint-split replacement term and the finite sampling loss. -/
theorem actual_first_stop_replacement {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) (hi' : i ≤ M)
    (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (F G : HiddenField a) (hF : F.mode = .contains) (hG : G.mode = .avoids)
    (hfi : ∀ X, F.test X ∈ Set.Icc 0 1) (hgi : ∀ X, G.test X ∈ Set.Icc 0 1)
    (hSizeI : F.insideSize = ((b.K : ℤ)+i).toNat+G.insideSize)
    (hSizeO : F.outsideSize = ((b.g : ℤ)-i).toNat+G.outsideSize)
    (hk' : 2 ≤ G.insideSize) (hFitI : F.insideSize ≤ b.m) (hFitO : F.outsideSize ≤ b.N) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let v (U : Row b.m) (V : Row b.N) (x : Fin b.m) :=
      𝔼 y ∈ V, (private_rank_mean f i (rankPairRow b hm (U,V)) -
        private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)))
    let d (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :=
      |F.test (rankPairRow b hm (U ∪ X,V ∪ Y))-G.test (rankPairRow b hm (X,Y))|
    let E := 𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l,
      (𝔼 x ∈ Uᶜ, v U V x)*
        (𝔼 X ∈ Uᶜ.powersetCard G.insideSize, 𝔼 Y ∈ Vᶜ.powersetCard G.outsideSize, d U V X Y)
    let D := 𝔼 A ∈ slice b.m F.insideSize, 𝔼 B ∈ slice b.N F.outsideSize,
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
        (𝔼 x ∈ A \ U, v U V x)*d U V (A \ U) (B \ V)
    0 ≤ E ∧ E ≤ D+Real.sqrt E/Real.sqrt (G.insideSize : ℝ) ∧
      f.average (fun o u => if f.cutoff o u = i then
        |F.value b ((chainOfOrders o).row i)-G.value b ((chainOfOrders o).row i)| else 0) ≤ E := by
  classical
  intro k l v d E D
  have hv (U : Row b.m) (hU : U ∈ slice b.m k) (V : Row b.N) (hV : V ∈ slice b.N l)
      (x : Fin b.m) (hx : x ∈ Uᶜ) : v U V x ∈ Set.Icc 0 1 := by
    have hKU : (U.card : ℤ) = (b.K : ℤ)+i := by
      rw [(mem_powersetCard.mp hU).2]
      exact Int.toNat_of_nonneg hI₀
    have hLV : (V.card : ℤ) = (b.g : ℤ)-i := by
      rw [(mem_powersetCard.mp hV).2]
      exact Int.toNat_of_nonneg hO₀.le
    exact first_stop_label_kernel_mem_unit_closed f hf hm i hi hi' U V hKU hLV x (mem_compl.mp hx)
  have hd (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :
      d U V X Y ∈ Set.Icc 0 1 := by
    refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [(hfi (rankPairRow b hm (U ∪ X,V ∪ Y))).1,(hgi (rankPairRow b hm (X,Y))).2]
    · linarith only [(hfi (rankPairRow b hm (U ∪ X,V ∪ Y))).2,(hgi (rankPairRow b hm (X,Y))).1]
  have hI' : k+G.insideSize ≤ b.m := hSizeI ▸ hFitI
  have hO' : l+G.outsideSize ≤ b.N := hSizeO ▸ hFitO
  have h := first_stop_replacement_disintegrated hk' hI' hO' v d hv hd
  change 0 ≤ E ∧ E ≤
      (𝔼 A ∈ slice b.m (k+G.insideSize), 𝔼 B ∈ slice b.N (l+G.outsideSize),
        𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
          (𝔼 x ∈ A \ U, v U V x)*d U V (A \ U) (B \ V))+
        Real.sqrt E/Real.sqrt (G.insideSize : ℝ) at h
  rw [← hSizeI,← hSizeO] at h
  refine ⟨h.1,h.2,?_⟩
  rw [actual_first_stop_row_disintegration f hf hm i hi hI₀ hI hO₀ hO
    (fun X => |F.value b X-G.value b X|)]
  exact expect_le_expect (s := slice b.m k) (fun U hU => expect_le_expect (s := slice b.N l)
    (fun V hV => mul_le_mul_of_nonneg_left
      (pair_field_difference_from_same_draw b hm F G hF hG (U,V)
        (by rw [(mem_powersetCard.mp hU).2]; exact hSizeI)
        (by rw [(mem_powersetCard.mp hV).2]; exact hSizeO))
      (expect_nonneg (fun x hx => (hv U hU V hV x hx).1))))

end WindowRanks
