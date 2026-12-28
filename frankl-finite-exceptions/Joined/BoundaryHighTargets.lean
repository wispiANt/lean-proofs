module

public import Joined.CompleteProtectedArrangement
public import Joined.PrescribedProtectedTargets
public import Joined.ProtectedUnionRegularity

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

set_option maxHeartbeats 1200000 in
open Classical in
/-- The prescribed-pool argument for a positive boundary rank, keeping
the population, entropy and loss budgets explicit. -/
theorem boundary_high_targets :
    ∃ (R₀ : ℕ) (C : ℝ), 1 < R₀ ∧ 0 < C ∧
      ∀ (a₀ : ℝ), 0 < a₀ → a₀ ≤ 1/2 → ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved h j R : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        0 < h → h < a.r → 0 < K → K ≤ a.d → 0 < a.d-K → j ≤ a.d-K →
        0 ≤ a.u → h*j ≤ a.t+moved → R₀ ≤ R →
        let b := shiftedSplit a K moved
        let k := K+j
        let l := b.g-j
        let n := b.N-1
        let trim := a.t+moved-h*j
        R*k ≤ b.m/h → R*l ≤ n/h → h*k+K ≤ b.m → h*l+b.g ≤ n →
        40*τ*(b.m : ℝ) ≤ (trim : ℝ)*K →
        (b.g : ℝ)/(b.N-h*l : ℕ) ≤ τ/2 →
        ∀ (y : Fin b.N) (B Q : ℝ), 0 ≤ B → 0 < Q → (trim : ℝ)+Q < a.t →
          let Y := (rankPairOutside b hm y).val
          let Z₀ : RowPair b.m b.N := (∅,∅)
          let U₀ := complementOutside b hm Z₀
          let V₀ := complementInside b hm Z₀
          let E₀ := complementAccepted b hm Z₀ D K b.g
          let S₀ := V₀.powersetCard K ×ˢ U₀.powersetCard b.g
          let p := b.p D (j : ℕ)
          (∀ z ∈ U₀, Y ≤ z) → 0 < p →
          (h : ℝ)*(C*(1+(-Real.log p)/Real.log R)) ≤ Q/4 →
          (h : ℝ)*(5*(-Real.log p)) ≤ B →
          density (S₀.filter (fun X => Y ∉ X.2)) (· ∉ E₀) +
            2*Real.sqrt (max ((K : ℝ)/(b.m-h*k : ℕ)) ((b.g : ℝ)/(n-h*l : ℕ))*
              ((B+1)/(1/4)-Real.log (1/4))) < τ/2 →
          density (S₀.filter (fun X => Y ∈ X.2)) (· ∉ E₀) +
            2*Real.sqrt (max ((K : ℝ)/(b.m-h*k : ℕ)) (((b.g-1 : ℕ) : ℝ)/(n-h*l : ℕ))*
              ((B+1)/(1/4)-Real.log (1/4))) < 1-a₀ →
          False := by
  classical
  obtain ⟨R₀,C,hR₀,hC,HT⟩ := prescribed_protected_targets
  refine ⟨R₀,C,hR₀,hC,?_⟩
  intro a₀ ha₀ haHalf
  obtain ⟨τ,hτ,hτsmall,HC⟩ := complete_protected_arrangement a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved h j R D hm hD hAd hh hhr hK hKd hg hj hu htrim hR
    b k l n trim hCap₁ hCap₂ hku hlv hBad hRestore y B Q hB hQ hLoss
    Y Z₀ U₀ V₀ E₀ S₀ p hMin hp hLoss₀ hCost h₀ h₁
  have hmB : b.m ≤ a.n := hm
  have hN : n+1 = b.N := by have hy := y.isLt; dsimp [n]; omega
  have hkl : k+l = a.d := by dsimp [k,l,b,shiftedSplit,Split.g]; omega
  have hRank : (k : ℤ)-b.K = (j : ℤ) := by simp [k,b,shiftedSplit]
  let T := productSlice b.m n k l
  let G := T.filter (fun X => protectedPairTo hN y false X ∈ acceptedRankPairs b hmB D k l)
  let A := acceptedRankPairs b hmB D K b.g
  let Q₀ := productSlice b.m n K b.g
  let Q₁ := productSlice b.m n K (b.g-1)
  let D₀ := Q₀.filter (fun X => protectedPairTo hN y false X ∈ A)
  let D₁ := Q₁.filter (fun X => protectedPairTo hN y true X ∈ A)
  have hk : k ≤ b.m := ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_add_right _ _)).trans hku
  have hl : l ≤ n := ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_add_right _ _)).trans hlv
  have hp' : 0 < b.p D ((k : ℤ)-b.K) := by rwa [hRank]
  obtain ⟨hG,hGCost⟩ := rank_target_avoidance_cost b hmB D hD hN y hk hl hkl hMin hp'
  change -Real.log ((G.card : ℝ)/T.card) ≤ -Real.log (b.p D ((k : ℤ)-b.K)) at hGCost
  rw [hRank] at hGCost
  have hLog : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hLoss' : (h : ℝ)*(C*(1+(-Real.log ((G.card : ℝ)/T.card))/Real.log R)) ≤ Q/4 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right hGCost hLog)) hC.le)
      (Nat.cast_nonneg _)).trans hLoss₀
  have hCost' : (h : ℝ)*(5*(-Real.log ((G.card : ℝ)/T.card))) ≤ B :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGCost (by norm_num)) (Nat.cast_nonneg _)).trans hCost
  have hR₀' := protected_union_reference b hmB D hN y (u := K) (v := b.g) hg false
  have hR₁' := protected_union_reference b hmB D hN y (u := K) (v := b.g) hg true
  simp only [ite_false,Bool.false_eq_true,iff_false] at hR₀'
  simp only [ite_true,iff_true] at hR₁'
  change density Q₀ (· ∉ D₀) = density (S₀.filter (fun X => Y ∉ X.2)) (· ∉ E₀) at hR₀'
  change density Q₁ (· ∉ D₁) = density (S₀.filter (fun X => Y ∈ X.2)) (· ∉ E₀) at hR₁'
  rw [← hR₀'] at h₀
  rw [← hR₁'] at h₁
  obtain ⟨P,F,hSel,hDis,hL,hV₀,hV₁⟩ := HT b.m n h k l (b.m/h) (n/h) K b.g (b.g-1)
    R G D₀ D₁ B (τ/2) (1-a₀) Q hR hh hCap₁ hCap₂
    (Nat.mul_div_le _ _) (Nat.mul_div_le _ _) hku hlv (by omega)
    hB hQ (filter_subset _ _) hG hLoss' hCost' h₀ h₁
  let X (i : Fin h) := protectedPairTo hN y false (P i)
  let W (i : Fin h) := protectedPairTo hN y false (F i)
  let Z := pairTargetUnion W
  have hZ : Z = protectedPairTo hN y false (pairTargetUnion F) := (protectedPairTo_union hN y F).symm
  obtain ⟨hF₁,hF₂⟩ := pairTargetUnion_card F (fun i => (hSel i).2) hDis
  have hF : pairTargetUnion F ∈ productSlice b.m n (h*k) (h*l) :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hF₁⟩,mem_powersetCard.mpr ⟨subset_univ _,hF₂⟩⟩
  obtain ⟨hy,hUC,hErase,hAvoid,hLink⟩ :=
    protected_union_complement_regular b hmB D hN y hku hlv hg (pairTargetUnion F) hF
      (τ/2) (1-a₀) hV₀ hV₁
  rw [← hZ] at hy hUC hErase hAvoid hLink
  have hXC (i : Fin h) : rankPairRow b hmB (X i) ∈ D :=
    (mem_filter.mp (mem_filter.mp (hSel i).1).2).2
  have hZleft : Z.1.card = h*k := by rw [hZ, (protectedPairTo_card hN y false _).1,hF₁]
  have hZright : Z.2.card = h*l := by
    rw [hZ,(protectedPairTo_card hN y false _).2,hF₂]
    rfl
  have hV : (complementInside b hmB Z).card = (a.r-h)*K+trim := by
    rw [complement_inside_card,hZleft,show b.m = a.t+a.r*K+moved from rfl]
    dsimp [k,trim]
    rw [Nat.mul_add,Nat.sub_mul]
    have h₂ := Nat.mul_le_mul_right K hhr.le
    omega
  have hU : (complementOutside b hmB Z).card ≤ (a.r-h)*b.g := by
    have hNgeom := (target_complement_lengths a K moved h j 0 hhr.le hKd hm).2
    have hLg : h*l ≤ b.N := by omega
    have H : ((complementOutside b hmB Z).card : ℤ) ≤ ((a.r-h : ℕ) : ℤ)*b.g := by
      rw [complement_outside_card,hZright,Nat.cast_sub hLg]
      have hN' : (b.N : ℤ)-(h*l : ℕ) = ((a.r-h : ℕ) : ℤ)*b.g -
          ((a.t : ℤ)+a.u+moved-h*j) := by
        have hj' : j ≤ b.g := hj
        have hN' := hNgeom
        change (b.N : ℤ)-(h : ℤ)*((b.g : ℤ)-j) =
          ((a.r-h : ℕ) : ℤ)*((b.g : ℤ)+0)-
            ((a.t : ℤ)+a.u+moved-((h : ℤ)*j-((a.r-h : ℕ) : ℤ)*0)) at hN'
        simpa only [Nat.cast_mul,Nat.cast_sub hj',add_zero,mul_zero,sub_zero,l] using hN'
      rw [hN']
      have h₂ : (h : ℤ)*j ≤ (a.t : ℤ)+moved := by exact_mod_cast htrim
      linarith only [hu,h₂]
    exact_mod_cast H
  have hBad' : 40*τ*((complementInside b hmB Z).card : ℝ) ≤ (trim : ℝ)*K :=
    (mul_le_mul_of_nonneg_left (by
      rw [complement_inside_card,hZleft]; exact_mod_cast Nat.sub_le b.m (h*k))
      (by positivity : 0 ≤ 40*τ)).trans hBad
  have hLL :
      (∑ i, (((rankPairRow b hmB (W i) \ rankPairRow b hmB (X i)).card : ℕ) : ℝ)) ≤ Q := by
    refine Eq.trans_le ?_ hL
    apply sum_congr rfl
    intro i _
    rw [rankPairRow_loss_size,Nat.cast_add,(protectedPairTo_loss hN y (F i) (P i)).1,
      (protectedPairTo_loss hN y (F i) (P i)).2]
  have hMin' (z : ℕ) (hz : z ∈ complementOutside b hmB Z) : Y ≤ z := by
    apply hMin z
    change z ∈ complementOutside b hmB Z₀
    unfold complementOutside at hz ⊢
    exact map_subset_map.mpr (subset_univ _) hz
  apply HC a K moved h trim D hm hD hAd X W (by omega) hK hg hXC hV hU hBad'
    (by linarith only [hLL,hLoss]) Y hy hMin' hErase
  · have h' : (complementOutside b hmB Z).card = b.N-h*l := by
      rw [complement_outside_card,hZright]
    rw [h']
    linarith only [hAvoid,hRestore]
  · linarith only [hLink]

end WindowRanks
