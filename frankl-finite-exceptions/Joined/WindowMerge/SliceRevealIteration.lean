module

public import Joined.Last.LevelsD
public import Joined.WindowMerge.SliceRevealConcentration
public import Joined.WindowMerge.SliceRevealSwap

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

noncomputable section

/-- A uniform label followed by a uniform completion produces a uniform slice. -/
theorem slice_first_label {Λ : Type*} [DecidableEq Λ]
    (U : Finset Λ) (m : ℕ) (F : Finset Λ → ℝ) :
    (𝔼 x ∈ U, 𝔼 S ∈ (U.erase x).powersetCard m, F (insert x S)) =
      𝔼 S ∈ U.powersetCard (m+1), F S := by
  let A (x : Λ) := (U.erase x).powersetCard m
  let f (p : Σ _ : Λ, Finset Λ) := insert p.1 p.2
  have hcard (x : Λ) (hx : x ∈ U) : (A x).card = (U.card-1).choose m := by
    simp [A, card_erase_of_mem hx]
  rw [Last.Lev.expect_sigma_const U A hcard (fun p => F (f p))]
  refine Last.Lev.expect_fiber f ?_ (q := m+1) (Nat.succ_pos _) ?_ F
  · rintro ⟨x,S⟩ hp
    obtain ⟨hx, hs⟩ := mem_sigma.mp hp
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hs
    refine mem_powersetCard.mpr ⟨insert_subset hx (hsub.trans (erase_subset _ _)), ?_⟩
    change (insert x S).card = m+1
    rw [card_insert_of_notMem (fun h => (mem_erase.mp (hsub h)).1 rfl), hsize]
  · intro T ht
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp ht
    rw [← hsize]
    refine card_bij' (fun p _ => p.1) (fun x _ => ⟨x, T.erase x⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x,S⟩ hp
      obtain ⟨_, h⟩ := mem_filter.mp hp
      rw [← h]
      exact mem_insert_self _ _
    · intro x hx
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hsub hx, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · intro j hj
        exact mem_erase.mpr ⟨(mem_erase.mp hj).1, hsub (mem_erase.mp hj).2⟩
      · rw [card_erase_of_mem hx, hsize, Nat.add_sub_cancel]
      · exact insert_erase hx
    · rintro ⟨x,S⟩ hp
      obtain ⟨hmem,h⟩ := mem_filter.mp hp
      have hs : x ∉ S := fun hx =>
        (mem_erase.mp ((mem_powersetCard.mp (mem_sigma.mp hmem).2).1 hx)).1 rfl
      change (⟨x, T.erase x⟩ : Σ _ : Λ, Finset Λ) = ⟨x,S⟩
      rw [← h]
      simp [f, erase_insert hs]
    · intro x _
      rfl

private theorem slice_uniform_reveal_exponential {Λ : Type*} [DecidableEq Λ]
    (U : Finset Λ) (F v : Λ → ℝ) (L τ θ : ℝ) (hU : U.Nonempty)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hv : ∀ i ∈ U, |v i| ≤ τ)
    (hF : ∀ i ∈ U, ∀ j ∈ U, |F i-F j| ≤ L*|v i-v j|)
    (hθ : |θ| * (2*L*τ) ≤ 1) :
    let m := 𝔼 i ∈ U, F i
    (𝔼 i ∈ U, Real.exp (θ*(F i-m))) ≤
      Real.exp (θ^2*L^2*(𝔼 i ∈ U, (v i)^2)) := by
  intro m
  let w (_ : U) := (U.card:ℝ)⁻¹
  have hc : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.card_ne_zero
  have hn : ∑ i : U, w i = 1 := by simp [w, hc]
  have hwij (H : Λ → ℝ) : (∑ i : U, w i * H i) = 𝔼 i ∈ U, H i := by
    rw [expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_coe_sort U (fun i => (U.card:ℝ)⁻¹ * H i)
  have h := slice_reveal_exponential w (fun i => F i) (fun i => v i) L τ θ
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hn hL hτ
    (fun i => hv i i.2) (fun i j => hF i i.2 j j.2) hθ
  dsimp only at h
  rw [hwij F, hwij (fun i => (v i)^2), hwij (fun i => Real.exp (θ*(F i-m)))] at h
  exact h

/-- The full bounded-increment exponential estimate for a score-Lipschitz
function of a uniform slice. The denominator is the minimum number of
unrevealed labels after a reveal. -/
theorem slice_reveal_mgf {Λ : Type*} [DecidableEq Λ]
    (U : Finset Λ) (k : ℕ) (hk : k < U.card)
    (F : Finset Λ → ℝ) (v : Λ → ℝ) (L τ θ : ℝ)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hv : ∀ i ∈ U, |v i| ≤ τ)
    (hF : ∀ i ∈ U, ∀ j ∈ U, ∀ S ⊆ U,
      i ∉ S → j ∉ S → S.card+1 = k →
        |F (insert i S)-F (insert j S)| ≤ L*|v i-v j|)
    (hθ : |θ| * (2*L*τ) ≤ 1) :
    let m := 𝔼 S ∈ U.powersetCard k, F S
    (𝔼 S ∈ U.powersetCard k, Real.exp (θ*(F S-m))) ≤
      Real.exp (θ^2*L^2*k*((∑ i ∈ U, (v i)^2)/(U.card-k:ℕ))) := by
  induction k generalizing U F with
  | zero => simp
  | succ k ih =>
    intro m
    let C (i : Λ) := 𝔼 S ∈ (U.erase i).powersetCard k, F (insert i S)
    let V := (∑ i ∈ U, (v i)^2)/(U.card-(k+1):ℕ)
    have hU : U.Nonempty := card_pos.mp (by omega)
    have hCm : (𝔼 i ∈ U, C i) = m := slice_first_label U k F
    have hC : ∀ i ∈ U, ∀ j ∈ U, |C i-C j| ≤ L*|v i-v j| :=
      slice_next_conditional_swap U k (by omega) F v L hL
        (fun i hi j hj S hS hni hnj hkS => hF i hi j hj S hS hni hnj (by omega))
    have hCmgf := slice_uniform_reveal_exponential U C v L τ θ hU hL hτ hv hC hθ
    rw [hCm] at hCmgf
    have hV : (𝔼 i ∈ U, (v i)^2) ≤ V := by
      rw [expect_eq_sum_div_card]
      exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
        (by exact_mod_cast (show 0 < U.card-(k+1) by omega))
        (by exact_mod_cast (Nat.sub_le U.card (k+1)))
    have hi (i : Λ) (hiU : i ∈ U) :
        (𝔼 S ∈ (U.erase i).powersetCard k, Real.exp (θ*(F (insert i S)-C i))) ≤
          Real.exp (θ^2*L^2*k*V) := by
      have hcard : (U.erase i).card-k = U.card-(k+1) := by rw [card_erase_of_mem hiU]; omega
      have hsub := erase_subset i U
      have hswap (j : Λ) (hj : j ∈ U.erase i) (l : Λ) (hl : l ∈ U.erase i)
          (S : Finset Λ) (hS : S ⊆ U.erase i) (hn₁ : j ∉ S) (hn₂ : l ∉ S)
          (hkS : S.card+1 = k) :=
        hF j (hsub hj) l (hsub hl) (insert i S) (insert_subset hiU (hS.trans hsub))
          (by simp [hn₁, (mem_erase.mp hj).1]) (by simp [hn₂, (mem_erase.mp hl).1])
          (by rw [card_insert_of_notMem (fun hx => (mem_erase.mp (hS hx)).1 rfl)]; omega)
      have hnext := ih (U.erase i) (by rw [card_erase_of_mem hiU]; omega)
        (fun S => F (insert i S)) (fun j hj => hv j (hsub hj))
        (fun j hj l hl S hS hn₁ hn₂ hkS => by
          simpa only [insert_comm i j, insert_comm i l] using hswap j hj l hl S hS hn₁ hn₂ hkS)
      refine hnext.trans (Real.exp_le_exp.mpr ?_)
      rw [hcard]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
          (Nat.cast_nonneg _)) (by positivity)
    rw [← slice_first_label U k (fun S => Real.exp (θ*(F S-m)))]
    calc
      _ ≤ (𝔼 i ∈ U, Real.exp (θ*(C i-m))*Real.exp (θ^2*L^2*k*V)) := by
        refine expect_le_expect fun i hiU => ?_
        have he (S : Finset Λ) : Real.exp (θ*(F (insert i S)-m)) =
            Real.exp (θ*(C i-m))*Real.exp (θ*(F (insert i S)-C i)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        simp_rw [he, ← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (hi i hiU) (Real.exp_nonneg _)
      _ ≤ Real.exp (θ^2*L^2*V)*Real.exp (θ^2*L^2*k*V) := by
        rw [← Finset.expect_mul]
        exact mul_le_mul_of_nonneg_right (hCmgf.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hV (by positivity)))) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

end
end WindowMerge
