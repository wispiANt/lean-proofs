module

public import Joined.Last.Pair

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace WindowRanks

open Last

private theorem smul_sdiff_inside {n m : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sides n m) (A : Finset (Fin n)) :
    (σ • A) \ inside n m = σ • (A \ inside n m) := by
  ext z
  rw [mem_sdiff, mem_smul_iff, mem_smul_iff, mem_sdiff]
  rw [← mem_smul_iff (σ := σ) (X := inside n m), smul_inside hσ]

open Classical in
/-- Disjoint labeled pools with prescribed sizes in each of the two parts.
The unused labels do not carry any order. -/
noncomputable def disjointPoolArrangements (n m h u v : ℕ) : Finset (Fin h → Finset (Fin n)) :=
  univ.filter fun Q =>
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
    ∀ i, ((Q i) ∩ inside n m).card = u ∧ ((Q i) \ inside n m).card = v

theorem pool_arrangement_permutation_marginal {n m h u v : ℕ}
    {Q : Fin h → Finset (Fin n)} (hQ : Q ∈ disjointPoolArrangements n m h u v)
    (F : (Fin h → Finset (Fin n)) → ℝ) :
    avg n m (fun σ => F (fun i => σ • Q i)) =
      𝔼 R ∈ disjointPoolArrangements n m h u v, F R := by
  classical
  let O := disjointPoolArrangements n m h u v
  have hmem (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m)
      (P : Fin h → Finset (Fin n)) (hP : P ∈ O) : σ • P ∈ O := by
    obtain ⟨hdis,hs⟩ := (mem_filter.mp hP).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      apply disjoint_left.mpr
      intro x hx hy
      exact disjoint_left.mp (hdis i j hij) (mem_smul_iff.mp hx) (mem_smul_iff.mp hy)
    · intro i
      change ((σ • P i) ∩ inside n m).card = u ∧ ((σ • P i) \ inside n m).card = v
      rw [smul_inter_inside hσ, smul_sdiff_inside hσ, card_smul', card_smul']
      exact hs i
  have htrans (P : Fin h → Finset (Fin n)) (hP : P ∈ O) :
      ∃ σ ∈ sides n m, σ • Q = P := by
    obtain ⟨hd,hs⟩ := (mem_filter.mp hQ).2
    obtain ⟨hd',hs'⟩ := (mem_filter.mp hP).2
    obtain ⟨σ,hσ,he⟩ := exists_perm_sets (m := m) Q P hd hd'
      (fun i => (hs i).1.trans (hs' i).1.symm) (fun i => (hs i).2.trans (hs' i).2.symm)
    exact ⟨σ,hσ,funext he⟩
  exact avg_orbit hmem hQ htrans F

open Classical in
/-- In the uniform ensemble of disjoint equal-sized pools, any one pool
has the uniform product-slice law. -/
theorem disjoint_pool_coordinate_uniform {n m h u v : ℕ}
    {Q : Fin h → Finset (Fin n)} (hQ : Q ∈ disjointPoolArrangements n m h u v)
    (i : Fin h) (f : Finset (Fin n) → ℝ) :
    (𝔼 P ∈ disjointPoolArrangements n m h u v, f (P i)) =
      𝔼 A ∈ (univ : Finset (Finset (Fin n))).filter
        (fun A => (A ∩ inside n m).card = u ∧ (A \ inside n m).card = v), f A := by
  classical
  rw [← pool_arrangement_permutation_marginal hQ (fun P => f (P i))]
  let S := (univ : Finset (Finset (Fin n))).filter
    (fun A => (A ∩ inside n m).card = u ∧ (A \ inside n m).card = v)
  have hsize : ((Q i) ∩ inside n m).card = u ∧ ((Q i) \ inside n m).card = v :=
    (mem_filter.mp hQ).2.2 i
  have hS (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) (A : Finset (Fin n)) (hA : A ∈ S) :
      σ • A ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [smul_inter_inside hσ, smul_sdiff_inside hσ, card_smul', card_smul']
    exact (mem_filter.mp hA).2
  have htrans (A : Finset (Fin n)) (hA : A ∈ S) :
      ∃ σ ∈ sides n m, σ • Q i = A := by
    have hsz := (mem_filter.mp hA).2
    obtain ⟨σ,hσ,he⟩ := exists_perm_sets (ι := Unit) (m := m)
      (fun _ => Q i) (fun _ => A) (by simp) (by simp)
      (fun _ => hsize.1.trans hsz.1.symm) (fun _ => hsize.2.trans hsz.2.symm)
    exact ⟨σ,hσ,he ()⟩
  exact avg_orbit hS (mem_filter.mpr ⟨mem_univ _,hsize⟩) htrans f

end WindowRanks
