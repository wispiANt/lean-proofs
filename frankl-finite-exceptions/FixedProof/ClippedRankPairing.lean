module

public import FixedProof.Last.Cutoff
public import FixedProof.LayerDirection

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- Splitting the covariance at the endpoints of the asymmetric
clipped chain, using the same baseline in both coordinates. -/
theorem clipped_rank_pairing {r n m d K L : ℕ} (F : Finset (Finset (Fin n)))
    (g : ℕ → Equiv.Perm (Fin n) → ℝ)
    (hB : (r - 1) * L ≤ K) (hL : K + L ≤ d) :
    let B := (r - 1) * L
    let J := Ioc (-(B : ℤ)) (L : ℤ)
    let outer := (range (d + 1)).filter (fun a => a + B ≤ K ∨ K + L < a)
    let term := fun a => weight n d m a * avg n m (fun σ =>
      (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * g a σ)
    (∑ a ∈ range (d + 1), term a) =
      (∑ j ∈ J, weight n d m (rank K j) * avg n m (fun σ =>
        (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * g (rank K j) σ)) +
        ∑ a ∈ outer, term a := by
  classical
  let B := (r - 1) * L
  let J := Ioc (-(B : ℤ)) (L : ℤ)
  let I := (range (d + 1)).filter (fun a => K < a + B ∧ a ≤ K + L)
  let O := (range (d + 1)).filter (fun a => a + B ≤ K ∨ K + L < a)
  let term := fun a => weight n d m a * avg n m (fun σ =>
    (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * g a σ)
  have hrank (j : ℤ) (hj : j ∈ J) : (rank K j : ℤ) = K + j := by
    obtain ⟨lo, _⟩ := mem_Ioc.mp hj
    unfold rank
    omega
  have eq : (∑ j ∈ J, weight n d m (rank K j) * avg n m (fun σ =>
      (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * g (rank K j) σ)) =
      ∑ a ∈ I, term a := by
    apply sum_bij (fun j _ => rank K j)
    · intro j hj
      obtain ⟨lo, hi⟩ := mem_Ioc.mp hj
      have e := hrank j hj
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega), by omega⟩
    · intro j hj k hk he
      have ej := hrank j hj
      have ek := hrank k hk
      omega
    · intro a ha
      obtain ⟨_, _, _⟩ := mem_filter.mp ha
      refine ⟨(a : ℤ) - K, ?_, ?_⟩
      · apply mem_Ioc.mpr
        constructor <;> omega
      · unfold rank
        omega
    · intro j hj
      have e := hrank j hj
      have e' : rank K j ≤ K ↔ j ≤ 0 := by omega
      simp only [term, e']
  change (∑ a ∈ range (d + 1), term a) = _ + ∑ a ∈ O, term a
  rw [eq]
  have ho : O = (range (d + 1)).filter (fun a => ¬ (K < a + B ∧ a ≤ K + L)) := by
    ext a
    simp only [O, mem_filter, mem_range]
    omega
  rw [ho, sum_filter_add_sum_filter_not]

end Last
