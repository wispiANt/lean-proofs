module

public import Joined.ChainInsertionScore

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem cutoff_rank_bounds {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f) (o : ChainOrders b) :
    -(M : ℝ) ≤ meanCutoff M f (chainOfOrders o) ∧ meanCutoff M f (chainOfOrders o) ≤ M := by
  have hTerm (i : ℕ) (hi : i ∈ range (M+M)) :
      f ((i : ℤ)+1-M) ((chainOfOrders o).row ((i : ℤ)+1-M)) ∈ Set.Icc (0 : ℝ) 1 := by
    have HH := mem_range.mp hi
    obtain ⟨hm,hK,h₁,h₂,h₃,h₄,_,_,hShift,_,_,_⟩ := hf
    exact (hShift _).1 _ (chain_row_mem_slice _ hm hK _ (by omega) (by omega) (by omega) (by omega))
  unfold meanCutoff
  have H := sum_le_sum (fun i hi => (hTerm i hi).2)
  simp only [sum_const,nsmul_eq_mul,card_range,mul_one,Nat.cast_add] at H
  constructor
  · linarith only [sum_nonneg (fun i hi => (hTerm i hi).1)]
  · linarith only [H]

private theorem insertion_cutoff_shift {a : Parameters} {b : Split a}
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f) (o v : ChainOrders b)
    (h : ∀ j : ℤ, -(M : ℤ) < j → j ≤ M →
      f j ((chainOfOrders o).row j) ≤ f (j-1) ((chainOfOrders v).row (j-1))) :
    meanCutoff M f (chainOfOrders o)-meanCutoff M f (chainOfOrders v) ≤ 1 := by
  let F (i : ℕ) := f ((i : ℤ)-M) ((chainOfOrders o).row ((i : ℤ)-M))
  let G (i : ℕ) := f ((i : ℤ)-M) ((chainOfOrders v).row ((i : ℤ)-M))
  have he (i : ℕ) (hi : i < M+M) : F (i+1) ≤ G i := by
    dsimp [F,G]
    push_cast
    have H := h ((i : ℤ)+1-M) (by omega) (by omega)
    rwa [show (i : ℤ)+1-M-1 = (i : ℤ)-M by omega] at H
  have hG₀ : G 0 ≤ 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hStart,_,_⟩ := hf
    simpa only [G,Nat.cast_zero,zero_sub,hStart] using (le_refl (1 : ℝ))
  have hG₁ : 0 ≤ G (M+M) := by
    obtain ⟨hm,hK,h₁,h₂,h₃,h₄,_,_,hShift,_,_,_⟩ := hf
    exact ((hShift _).1 _ (chain_row_mem_slice _ hm hK _ (by omega) (by omega) (by omega) (by omega))).1
  have H := cutoff_sum_shift_bound (M+M) F G he hG₀ hG₁
  unfold meanCutoff
  simp only [F,G,Nat.cast_add,Nat.cast_one] at H
  linarith only [H]

set_option maxHeartbeats 850000 in
theorem inside_insertion_cutoff_upper {a : Parameters} {b : Split a} {n : ℕ} (h : n+1=b.m)
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (x : Fin (n+1)) (p q : Fin b.m) (hpq : p ≤ q)
    (u : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin b.N)) :
    meanCutoff M f (chainOfOrders (insideInsertionEquiv h x (p,(u,v)))) -
      meanCutoff M f (chainOfOrders (insideInsertionEquiv h x (q,(u,v)))) ≤ 1 := by
  classical
  let hm := hf.1
  let I := (finCongr h).toEmbedding.trans (insideLabel hm)
  let O := outsideLabel hm
  let P := insideInsertionEquiv h x (p,(u,v))
  let Q := insideInsertionEquiv h x (q,(u,v))
  have hIO (i : Fin (n+1)) (o : Fin b.N) : I i < O o := by
    change (finCongr h i).val < b.m+o.val
    have := (finCongr h i).isLt
    omega
  apply insertion_cutoff_shift M L f hf P Q
  intro j hj hj'
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  have h₁ := hf.2.2.1
  have h₂ := hf.2.2.2.2.2.1
  have h₃ := hf.2.2.2.2.1
  have hk : 0 < k := by dsimp [k]; omega
  have hl : l < b.N := by dsimp [l]; omega
  have hk₀ : ((b.K : ℤ)+(j-1)).toNat = k-1 := by dsimp [k]; omega
  have hl₀ : ((b.g : ℤ)-(j-1)).toNat = l+1 := by dsimp [l]; omega
  have hP := inside_insertion_row h hm x p u v j
  have hQ := inside_insertion_row h hm x q u v j
  have hQ₀ := inside_insertion_row h hm x q u v (j-1)
  rw [hk₀,hl₀] at hQ₀
  change f j ((chainOfOrders P).row j) ≤ f (j-1) ((chainOfOrders Q).row (j-1))
  change _ = prefixSplitRow I O _ _ k l at hP hQ
  change _ = prefixSplitRow I O _ _ (k-1) (l+1) at hQ₀
  rw [hP,hQ₀]
  refine inside_insertion_step I O hIO x ((finCongr h).symm p) ((finCongr h).symm q)
    (by exact hpq) u v k l hk hl (f j) (f (j-1)) ?_ ?_
  · dsimp only
    rw [← hP]
    exact fun i hi w hw => chain_rank_step_test M L f hf j hj hj' P ((finCongr h) i) w hi hw
  · rw [← hQ,← hQ₀]
    have hNest := hf.2.2.2.2.2.2.2.2.2.2.2
    have H := hNest (chainOfOrders Q) (j-1) (by omega) (by omega)
    rwa [show j-1+1=j by omega] at H

set_option maxHeartbeats 850000 in
theorem outside_insertion_cutoff_lower {a : Parameters} {b : Split a} {n : ℕ} (h : n+1=b.N)
    (M : ℕ) (L : ℤ) (f : ℤ → Test a.n) (hf : RankTests b M L f)
    (x : Fin (n+1)) (p q : Fin b.N) (hpq : p ≤ q)
    (v : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin b.m)) :
    -1 ≤ meanCutoff M f (chainOfOrders (outsideInsertionEquiv h x (p,(v,u)))) -
      meanCutoff M f (chainOfOrders (outsideInsertionEquiv h x (q,(v,u)))) := by
  classical
  let hm := hf.1
  let I := insideLabel hm
  let O := (finCongr h).toEmbedding.trans (outsideLabel hm)
  let P := outsideInsertionEquiv h x (p,(v,u))
  let Q := outsideInsertionEquiv h x (q,(v,u))
  have hIO (i : Fin b.m) (o : Fin (n+1)) : I i < O o := by
    change i.val < b.m+(finCongr h o).val
    have := i.isLt
    omega
  suffices H : meanCutoff M f (chainOfOrders Q)-meanCutoff M f (chainOfOrders P) ≤ 1 by
    linarith only [H]
  apply insertion_cutoff_shift M L f hf Q P
  intro j hj hj'
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  have h₁ := hf.2.2.1
  have h₂ := hf.2.2.2.1
  have h₃ := hf.2.2.2.2.1
  have hk : 0 < k := by dsimp [k]; omega
  have hkM : k ≤ b.m := by dsimp [k]; omega
  have hk₀ : ((b.K : ℤ)+(j-1)).toNat = k-1 := by dsimp [k]; omega
  have hl₀ : ((b.g : ℤ)-(j-1)).toNat = l+1 := by dsimp [l]; omega
  have hQ := outside_insertion_row h hm x q v u j
  have hP₀ := outside_insertion_row h hm x p v u (j-1)
  have hQ₀ := outside_insertion_row h hm x q v u (j-1)
  rw [hk₀,hl₀] at hP₀ hQ₀
  change f j ((chainOfOrders Q).row j) ≤ f (j-1) ((chainOfOrders P).row (j-1))
  change _ = prefixSplitRow I O _ _ k l at hQ
  change _ = prefixSplitRow I O _ _ (k-1) (l+1) at hP₀ hQ₀
  rw [hQ,hP₀]
  refine outside_insertion_step I O hIO x ((finCongr h).symm p) ((finCongr h).symm q)
    (by exact hpq) u v k l hk hkM (f j) (f (j-1)) ?_ ?_
  · dsimp only
    rw [← hQ]
    exact fun i hi w hw => chain_rank_step_test M L f hf j hj hj' Q i ((finCongr h) w) hi hw
  · rw [← hQ,← hQ₀]
    have hNest := hf.2.2.2.2.2.2.2.2.2.2.2
    have H := hNest (chainOfOrders Q) (j-1) (by omega) (by omega)
    rwa [show j-1+1=j by omega] at H

end WindowRanks
