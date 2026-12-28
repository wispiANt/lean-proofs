module

public import Joined.FiniteStoppedProcess

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The maximum of an adapted finite martingale has a threshold tail
controlled by its terminal square moment. Its first hitting time is
constructed from the observed process. -/
theorem finite_predictable_first_hit_bound {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (M : ℕ → Ω → ℝ) (h : ℕ → Ω → H)
    (a : ℝ) (ha : 0 < a) (hw : ∀ x, 0 ≤ w x)
    (hNested : ∀ i j, i ≤ j → ∀ x y, h j x = h j y → h i x = h i y)
    (hAdapted : ∀ i ≤ N, ∀ x y, h i x = h i y → M i x = M i y)
    (hMean : ∀ i < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(M (i+1) x-M i x)) = 0) :
    (∑ x, if ∃ i ≤ N, a ≤ |M i x| then w x else 0) ≤
      (∑ x, w x*(M N x)^2)/a^2 := by
  classical
  let P (x : Ω) (i : ℕ) := i ≤ N ∧ a ≤ |M i x|
  let E (x : Ω) := ∃ i, P x i
  let τ (x : Ω) := if hx : E x then Nat.find hx else N
  have hτ (x : Ω) : τ x ≤ N := by
    unfold τ
    split_ifs with hx
    · exact (Nat.find_spec hx).1
    · exact le_rfl
  have hHit (x : Ω) (hx : E x) : a ≤ |M (τ x) x| := by
    rw [show τ x = Nat.find hx from dif_pos hx]
    exact (Nat.find_spec hx).2
  have hMeas (n : ℕ) (hn : n < N) (x y : Ω) (he : h n x = h n y) :
      (if τ x ≤ n then M (τ x) x else 0) = if τ y ≤ n then M (τ y) y else 0 := by
    have hImp (p q : Ω) (he' : h n p = h n q) (hp : τ p ≤ n) :
        τ q = τ p := by
      have hEp : E p := by
        by_contra hnP
        have H : τ p = N := dif_neg hnP
        omega
      have hC (i : ℕ) (hi : i ≤ n) : M i p = M i q :=
        hAdapted i (by omega) p q (hNested i n hi p q he')
      have hEq : M (τ p) p = M (τ p) q := hC _ hp
      have hEq' : τ p = Nat.find hEp := dif_pos hEp
      have hQ : P q (τ p) := ⟨hτ p,hEq ▸ hHit p hEp⟩
      have hEqQ : E q := ⟨τ p,hQ⟩
      have hτq : τ q = Nat.find hEqQ := dif_pos hEqQ
      have hle : τ q ≤ τ p := hτq.symm ▸ Nat.find_min' hEqQ hQ
      have hQP : P p (τ q) := ⟨hτ q,(hC (τ q) (hle.trans hp)).symm ▸ hHit q hEqQ⟩
      exact le_antisymm hle (hEq'.symm ▸ Nat.find_min' hEp hQP)
    by_cases hx : τ x ≤ n
    · have hEq := hImp x y he hx
      rw [if_pos hx,if_pos (hEq.symm ▸ hx),hEq]
      exact hAdapted (τ x) (hτ x) x y (hNested (τ x) n hx x y he)
    · have hy : ¬ τ y ≤ n := fun hy => hx ((hImp y x he.symm hy).symm ▸ hy)
      rw [if_neg hx,if_neg hy]
  let test (n : ℕ) (z : H) :=
    if hz : ∃ x, h n x = z then
      let x := Classical.choose hz
      if τ x ≤ n then M (τ x) x else 0
    else 0
  have hTest (n : ℕ) (hn : n < N) (x : Ω) :
      (if τ x ≤ n then M (τ x) x else 0) = test n (h n x) := by
    have hx : ∃ y, h n y = h n x := ⟨x,rfl⟩
    unfold test
    rw [dif_pos hx]
    exact hMeas n hn x _ (Classical.choose_spec hx).symm
  refine (le_of_eq ?_).trans (finite_stopped_process_square_tail N w M τ h test E a ha hw hτ hHit hTest hMean)
  exact sum_congr rfl fun x _ => by
    by_cases hx : E x <;> simp [E,P] at hx ⊢ <;> simp [hx]

end WindowRanks
