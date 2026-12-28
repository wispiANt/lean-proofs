module

public import Joined.Recover.RankChangeTransfer
public import Joined.Recover.RankSplit

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Relabel the population of a slice as an initial natural interval
and apply the rank-change estimate to a Lipschitz test. -/
theorem local_slice_rank_lipschitz {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x) (F : ℝ → ℝ)
    (K : ℝ) (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    |expectation (slice n l) (fun A => F (∑ x ∈ A, w x)) -
      expectation (slice n k) (fun A => F (∑ x ∈ A, w x))| ≤
      (l-k : ℕ)*(K*(∑ x, w x)/n) := by
  classical
  let e := @Fin.valEmbedding n
  let v (i : ℕ) : ℝ := if h : i<n then w ⟨i,h⟩ else 0
  let V := range n
  have he : (univ : Finset (Fin n)).map e = V := by
    ext i
    rw [mem_map,mem_range]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  have hv (i : Fin n) : v (e i)=w i := by
    change (if h : i.val<n then w ⟨i.val,h⟩ else 0)=_
    rw [dite_eq_left i.isLt]
  have hnonneg (i : ℕ) (hi : i ∈ V) : 0 ≤ v i := by
    simp only [v,dite_eq_left (mem_range.mp hi)]
    exact hw _
  have hEq (j : ℕ) :
      avg V j (fun A => F (∑ y ∈ A, v y)) =
        expectation (slice n j) (fun A => F (∑ x ∈ A, w x)) := by
    unfold avg expectation
    rw [← he,powersetCard_map,sum_map,card_map,card_univ,Fintype.card_fin]
    change (∑ A ∈ slice n j, F (∑ y ∈ A.map e, v y))/(n.choose j : ℝ) = _
    rw [show (slice n j).card = n.choose j by rw [slice,card_powersetCard,card_univ,Fintype.card_fin]]
    simp only [sum_map,hv,Function.Embedding.coe_subtype]
  have hSum : (∑ x ∈ V, v x) = ∑ x, w x := by rw [← he,sum_map]; simp only [hv,Function.Embedding.coe_subtype]
  have h := slice_rank_lipschitz V hkl (show l ≤ V.card by simpa [V] using hl) v hnonneg F K hF
  rw [hEq,hEq,hSum,show V.card=n by simp [V]] at h
  exact h

end Window.Recover
