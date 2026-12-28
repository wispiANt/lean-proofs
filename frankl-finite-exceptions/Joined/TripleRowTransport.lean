module

public import Joined.TrialContinuationStep
public import Joined.TriplePrivateSlice

@[expose] public section

open Finset
open scoped NNReal BigOperators

namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem triple_private_row_transport (v₁ v₂ : ℝ≥0) (M : ℝ) (hM : 0 ≤ M) :
    ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (n a e l j : ℕ) (_he : 0 < e) (_hj : 0 < j)
    (_hsize : (↑(a+n : ℕ) : ℝ) + ↑(l+1 : ℕ) ≤ (4/5 : ℝ) * Fintype.card α)
    (_hab : (↑(a+n : ℕ) : ℝ) ≤ 6 * ↑(l+1 : ℕ)) (_hba : (↑(l+1 : ℕ) : ℝ) ≤ 6 * a)
    (_hroom : a+n-1 + 2*(l+1) ≤ Fintype.card α)
    (_hout : e+n+j ≤ Fintype.card β)
    (f g : Finset α → Finset β → ℝ) (mask : Finset α → Finset β → Bool)
    (c : α → ℝ) (_hc : ∑ x : α, c x = 0) (d : β → ℝ) (_hd : ∑ y : β, d y = 0)
    (L R T U V : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hcL : ∀ x, |c x| ≤ L) (_hdL : ∀ y, |d y| ≤ L)
    (_hf : ∀ X ∈ powersetCard (a+n) univ, ∀ Y ∈ powersetCard e univ,
      |f X Y| ≤ if mask X Y then (1 : ℝ) else 0)
    (_hm : (𝔼 X ∈ powersetCard (a+n) univ, 𝔼 Y ∈ powersetCard e univ,
      if mask X Y then (1 : ℝ) else 0) ≤ min (R^2) (U^4))
    (_hg : (𝔼 X ∈ powersetCard (l+1) univ, 𝔼 Y ∈ powersetCard j univ,
      g X Y ^ 2) ≤ T ^ 2)
    (_hg4 : (𝔼 X ∈ powersetCard (l+1) univ, 𝔼 Y ∈ powersetCard j univ,
      g X Y ^ 4) ≤ V ^ 4)
    (s : ℝ) (_hs : 1 ≤ s) (η : ℝ) (_hη : 0 < η)
    (_ha : (η*s)^2 ≤ a) (_hl : (η*s)^2 ≤ ↑(l+1 : ℕ))
    (_hdim : (η*s)^2 ≤ (Fintype.card β : ℝ) - ↑(e+n+j : ℕ))
    (b : Finset α × Finset β → ℝ × ℝ) (u : ℝ × ℝ),
    let W (w : ℝ × ℝ) := M * Real.exp (-((v₁ : ℝ)*w.1^2 + (v₂ : ℝ)*w.2^2)/2)
    let Z := 2 * (u.1^2 * (v₁ : ℝ) + u.2^2 * (v₂ : ℝ))
    let H := M*(1+Z)
    let score (X : Finset α) (Y : Finset β) :=
      ((∑ x ∈ X, c x) + ∑ y ∈ Y, d y) / s
    let E (k t : ℕ) (test : Finset α → Finset β → ℝ) :=
      𝔼 X ∈ powersetCard k (univ : Finset α),
        𝔼 Y ∈ powersetCard (l+1) (univ \ X),
          𝔼 S ∈ powersetCard t (univ : Finset β),
            𝔼 T ∈ powersetCard j (univ \ S),
              test X S * g Y T * W (score X S • u + b (Y,T))
    let prior (X : Finset α) (Y : Finset β) :=
      trialPrivateRowTest univ (List.replicate n true)
        (fun S => trialPrivateRowTest univ (List.replicate n false) (f S) Y) X
    |E a (e+n) prior - E (a+n) e f| ≤
      n * (((8*L*H/η + 4*(M*Z)*L^2 + 800*M/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))) := by
  intro α β _ _ _ _ n a e l j he hj hsize hab hba hroom hout f g mask c hc d hd
    L R T U V hL hR hT hU hV hcL hdL hf hm hg hg4 s hs η hη ha hl hdim b u
    W Z H score E prior
  let F (m : ℕ) (X : Finset α) (Y : Finset β) :=
    trialPrivateRowTest univ (List.replicate m true)
      (fun S => trialPrivateRowTest univ (List.replicate m false) (f S) Y) X
  let path (i : ℕ) := E (a+i) (e+(n-i)) (F (n-i))
  let cost := ((8*L*H/η + 4*(M*Z)*L^2 + 800*M/η^2) / s^2 * (R*T) +
        (10*L*H/η) / s^2 * (U*V))
  have step (i : ℕ) (hi : i < n) : |path i - path (i+1)| ≤ cost := by
    let z := n-(i+1)
    let k := a+(i+1)
    let t := e+z
    have hk : k + z = a+n := by unfold k z; omega
    have ht : t+1 = e+(n-i) := by unfold t z; omega
    obtain ⟨A,C,q,hA,hC,hAC,hq⟩ := trial_free_positions (α := α) k l (by omega)
    obtain ⟨B,D,r,hB,hD,hBD,hr⟩ := trial_free_positions (α := β) t j (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by unfold k at hA; omega)
    have hsmall : (k : ℝ) ≤ ↑(a+n : ℕ) := by exact_mod_cast (show k ≤ a+n by omega)
    have hlarge : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by unfold k; omega)
    have hf' (m) (hmm : m = 2 ∨ m = 4) :
        (𝔼 X ∈ powersetCard A.card univ, 𝔼 Y ∈ powersetCard B.card univ, F z X Y ^ m) ≤
          min (R^2) (U^4) := by
      rw [hA,hB]
      refine (trial_path_moment z k e (by omega) (by omega) f mask ?_ m hmm).trans ?_
      · rw [hk]; exact hf
      · rw [hk]; exact hm
    have ht' := triple_private_slice_step v₁ v₂ M hM A C B D hAC p hp hBD q hq
      (by rw [hA,hC]; exact (add_le_add hsmall le_rfl).trans hsize)
      (by rw [hA,hC]; exact hsmall.trans hab)
      (by rw [hA,hC]; exact hba.trans (by gcongr))
      (by omega) (by omega) (by omega) (F z) g c hc L R T U V hL hR hT hU hV hcL
      ((hf' 2 (Or.inl rfl)).trans (min_le_left _ _)) (by rw [hC,hD]; exact hg)
      ((hf' 4 (Or.inr rfl)).trans (min_le_right _ _)) (by rw [hC,hD]; exact hg4)
      r hr d hd hdL s hs η hη (by rw [hA]; exact ha.trans hlarge) (by rw [hC]; exact hl)
      (by rw [card_union_of_disjoint hBD,hB,hD]; exact hdim.trans (sub_le_sub_left (by exact_mod_cast (show t+j ≤ e+n+j by omega)) _))
      b u
    rw [hA,hB,hC,hD,show k-1 = a+i by unfold k; omega,ht] at ht'
    have hfstep : F (n-i) = fun X Y => 𝔼 x ∈ univ \ X, 𝔼 y ∈ Y, F z (insert x X) (Y.erase y) := by
      rw [show n-i = z+1 by unfold z; omega]
      exact funext fun X => funext fun Y => trial_product_continuation_step z f X Y
    unfold path
    rw [hfstep]
    exact ht'
  have hsum : |path 0 - path n| ≤ n * cost := by
    rw [← sum_range_sub' path n]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, cost := sum_le_sum fun i hi => step i (mem_range.mp hi)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  simpa only [path, Nat.sub_zero, Nat.sub_self, Nat.add_zero, F, prior, List.replicate_zero,
    trialPrivateRowTest] using hsum

end Window.Pairs
