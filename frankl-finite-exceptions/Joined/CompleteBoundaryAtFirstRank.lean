module

public import Joined.ProtectedCompletion

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 700000 in
open Classical in
/-- The first rank beyond the shifted block admits no accepted target
whose central complement has small missing density and a good least
outside link. -/
theorem first_rank_target_impossible (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        2 ≤ a.r → 2 ≤ a.t → a.r ≤ 100*a.t → 0 ≤ a.u →
        0 < K → K ≤ a.d → moved+1 ≤ a.d-K → 0 < a.d-K →
        width a K + moved ≤ 2*a.r*K →
        let b := shiftedSplit a K moved
        ∀ Z ∈ acceptedRankPairs b hm D (K+moved+1) (b.g-(moved+1)),
        let V := complementInside b hm Z
        let U := complementOutside b hm Z
        let E := complementAccepted b hm Z D K b.g
        let S := V.powersetCard K ×ˢ U.powersetCard b.g
        ∀ y ∈ U, (∀ z ∈ U, y ≤ z) → b.g ≤ (U.erase y).card →
          density (S.filter (fun X => y ∉ X.2)) (· ∉ E) + (b.g : ℝ)/U.card ≤ τ →
          a₀ ≤ density (S.filter (fun X => y ∈ X.2)) (· ∈ E) → False := by
  classical
  obtain ⟨τ,hτ,hτsmall,hc⟩ := complete_central_targets a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved D hm hD hAd hr ht hrt hu hK hKd hj hg hpop
    b Z hZ V U E S y hy hmin hVol hAvoid hLink
  have hmB : b.m ≤ a.n := hm
  have hZs := (mem_filter.mp hZ).1
  obtain ⟨hI,hO⟩ := mem_product.mp hZs
  have hCI := (mem_powersetCard.mp hI).2
  have hCO := (mem_powersetCard.mp hO).2
  have hVC : V.card = b.m - (K+(moved+1)) := by
    rw [show V = complementInside b hmB Z from rfl,complement_inside_card b hmB Z,hCI]
    ac_rfl
  have hUC : U.card = b.N - (b.g-(moved+1)) := by
    rw [show U = complementOutside b hmB Z from rfl,complement_outside_card b hmB Z,hCO]
  have hW : b.m = a.r*K+a.t+moved := by
    change a.t + a.r*K + moved = _
    omega
  have hVeq : V.card = (a.r-1)*K+(a.t-1) := by
    rw [hVC,hW,Nat.sub_mul]
    simp only [one_mul]
    have hrK : K ≤ a.r*K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hUlo : b.g ≤ U.card := hVol.trans card_erase_le
  have hUhi : U.card ≤ (a.r-1)*b.g := by
    have hN : (b.N : ℤ) = a.r * (b.g : ℤ) - ((a.t : ℤ)+a.u+moved) := by
      have H := (target_complement_lengths a K moved 0 0 0 (Nat.zero_le _) hKd hm).2
      simpa [b] using H
    have hb : b.g-(moved+1) ≤ b.N := by rw [← hCO]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hSub : (U.card : ℤ) = (a.r : ℤ)*b.g-(a.t : ℤ)-a.u-(b.g : ℤ)+1 := by
      rw [hUC,Nat.cast_sub hb,hN,Nat.cast_sub (show moved+1 ≤ b.g from hj),Nat.cast_add,Nat.cast_one]
      ring
    rw [Nat.sub_mul,one_mul]
    have H : b.g ≤ a.r*b.g := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (show (U.card : ℤ) ≤ ((a.r*b.g-b.g : ℕ) : ℤ) from by
      rw [Nat.cast_sub H,Nat.cast_mul]
      linarith only [hSub,hu,show (2:ℤ) ≤ a.t by exact_mod_cast ht])
  have hVBound : V.card ≤ 2*a.r*K := (hVC.trans_le (Nat.sub_le _ _)).trans hpop
  have hBudget : 40*τ*(V.card : ℝ) ≤ (↑(a.t-1) : ℝ)*K := by
    have h₁ : (V.card : ℝ) ≤ 2*(a.r : ℝ)*K := by exact_mod_cast hVBound
    have h₂ : (a.r : ℝ) ≤ 100*a.t := by exact_mod_cast hrt
    have h₃ : (2 : ℝ) ≤ a.t := by exact_mod_cast ht
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 40*τ by positivity)
    have h₅ := mul_le_mul_of_nonneg_right hτsmall (show 0 ≤ 40*(2*(a.r : ℝ)*K) by positivity)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) K)
    have h₇ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) K)
    rw [Nat.cast_sub (by omega : 1 ≤ a.t),Nat.cast_one]
    nlinarith only [h₄,h₅,h₆,h₇]
  have hMissing : density S (· ∉ E) ≤ τ := by
    have h := restore_protected_right_density V U K b.g y hy (by
      rw [hVeq]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < a.r-1)).trans (Nat.le_add_right _ _))
      hVol (· ∉ E)
    linarith only [(le_abs_self _).trans h,hAvoid]
  have hLinkAll (z : ℕ) (hz : z ∈ U) : a₀ ≤ density (S.filter (fun X => z ∈ X.2)) (· ∈ E) :=
    hLink.trans (product_right_link_mono V U K b.g E (complement_right_shift b hm Z D hD K b.g)
      (fun X Y h => (mem_powersetCard.mp (mem_product.mp (mem_filter.mp h).1).2).2)
      y z hy hz (hmin z hz))
  have hSingle : pairTargetUnion (fun _ : Fin 1 => Z) = Z := by
    apply Prod.ext <;> ext x <;> simp [pairTargetUnion,Fin.exists_fin_one]
  have H := hc a K moved 1 (a.t-1) D hm hD hAd (fun _ => Z) (fun _ => Z)
    (show 0 < a.r-1 by omega) hK hg (fun _ => (mem_filter.mp hZ).2)
  dsimp only at H
  rw [hSingle] at H
  exact H hVeq hUlo hUhi hBudget hMissing hLinkAll (by
    simp [Nat.sub_lt (show 0 < a.t by omega) Nat.zero_lt_one])

end WindowRanks
