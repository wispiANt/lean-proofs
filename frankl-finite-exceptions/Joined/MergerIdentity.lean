module

public import Joined.DiscreteMerger
public import Joined.PairIdentities

@[expose] public section

open Finset

namespace WindowRanks

/-- Joint passing when the second group starts after the current
first cutoff. The second index uses strict survival. -/
noncomputable def mergerJoint {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (i j : ℕ) : ℝ :=
  ∑ ω, if i ≤ X ω ∧ j < Y i ω then w ω else 0

/-- Joint passing with the previous start retained for the second group.
On ordered slice rows this gives exactly the common inside label and
the free outside label. -/
noncomputable def mergerOverlap {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (i j : ℕ) : ℝ :=
  ∑ ω, if i ≤ X ω ∧ j < Y (i - 1) ω then w ω else 0

theorem merger_first_stop_mass {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (i j : ℕ) :
    ∑ ω, (if X ω = i ∧ j < Y i ω then w ω else 0) =
      mergerJoint w X Y i j - mergerOverlap w X Y (i + 1) j := by
  unfold mergerJoint mergerOverlap
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro ω _
  simp only [Nat.add_sub_cancel]
  by_cases H : j < Y i ω
  · simp only [H, and_true]
    split_ifs <;> first | omega | ring
  · simp [H]

private theorem delayed_cutoff_test {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (N M : ℕ)
    (hX : ∀ ω, X ω < N) (hY : ∀ i ω, Y i ω ≤ M) (φ : ℕ → ℝ) :
    (∑ ω, w ω * φ (X ω + Y (X ω) ω)) =
      (∑ ω, w ω * φ (X ω)) +
        ∑ j ∈ range M, ∑ i ∈ range N,
          (φ (i + j + 1) - φ (i + j)) *
            (mergerJoint w X Y i j - mergerOverlap w X Y (i + 1) j) := by
  classical
  have ht (a m : ℕ) : ∑ j ∈ range m, (φ (a + j + 1) - φ (a + j)) =
      φ (a + m) - φ a := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.add_assoc]; ring
  have hrow (ω : Ω) : φ (X ω + Y (X ω) ω) = φ (X ω) +
      ∑ j ∈ range M, if j < Y (X ω) ω then
        φ (X ω + j + 1) - φ (X ω + j) else 0 := by
    rw [← sum_filter]
    have hfilter : (range M).filter (fun j => j < Y (X ω) ω) = range (Y (X ω) ω) := by
      ext j
      simp only [mem_filter, mem_range]
      have := hY (X ω) ω
      omega
    rw [hfilter, ht]
    ring
  calc
    _ = (∑ ω, w ω * φ (X ω)) +
        ∑ j ∈ range M, ∑ ω, w ω * (if j < Y (X ω) ω then
          φ (X ω + j + 1) - φ (X ω + j) else 0) := by
      simp_rw [hrow, mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm (s := (univ : Finset Ω)) (t := range M)]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro j _
      simp_rw [← merger_first_stop_mass, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      rw [sum_eq_single (X ω)]
      · simp only [true_and]
        split_ifs <;> ring
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact False.elim (h (mem_range.mpr (hX ω)))

/-- The finite identity (24.1) after choosing a lower clip for each
cutoff. The reference delayed law has an independent second group
and hence equal joint and overlap values at a given pair of offsets. -/
theorem merger_difference_identity {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (X : Ω → ℕ) (Y : ℕ → Ω → ℕ)
    (X' Z : Λ → ℕ) (N M : ℕ)
    (hX : ∀ ω, X ω < N) (hY : ∀ i ω, Y i ω ≤ M)
    (hX' : ∀ a, X' a < N) (hZ : ∀ a, Z a ≤ M)
    (sameFirst : ∀ f : ℕ → ℝ, (∑ ω, w ω * f (X ω)) = ∑ a, u a * f (X' a))
    (hfirst : ∀ j < M, mergerOverlap w X Y 0 j =
      mergerJoint u X' (fun _ => Z) 0 j)
    (φ : ℕ → ℝ) :
    (∑ ω, w ω * φ (X ω + Y (X ω) ω)) -
      (∑ a, u a * φ (X' a + Z a)) =
        ∑ j ∈ range M,
          ((∑ i ∈ range N, ((φ (i + j + 1) - φ (i + j)) -
              (φ (i + j) - φ (i + j - 1))) *
              (mergerJoint w X Y i j - mergerJoint u X' (fun _ => Z) i j)) +
           ∑ i ∈ range N, (φ (i + j) - φ (i + j - 1)) *
              (mergerJoint w X Y i j - mergerOverlap w X Y i j)) := by
  rw [delayed_cutoff_test w X Y N M hX hY φ,
    delayed_cutoff_test u X' (fun _ => Z) N M hX' (fun _ => hZ) φ, sameFirst φ]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  let d (i : ℕ) := mergerJoint w X Y i j
  let o (i : ℕ) := mergerOverlap w X Y i j
  let q (i : ℕ) := mergerJoint u X' (fun _ => Z) i j
  let step (i : ℕ) := φ (i + j) - φ (i + j - 1)
  have ho : o N = q N := by
    unfold o q mergerOverlap mergerJoint
    have hW (ω : Ω) : ¬ N ≤ X ω := not_le.mpr (hX ω)
    have hV (a : Λ) : ¬ N ≤ X' a := not_le.mpr (hX' a)
    simp [hW, hV]
  have hshift (i : ℕ) : step (i + 1) = φ (i + j + 1) - φ (i + j) := by
    unfold step
    rw [show i + 1 + j = i + j + 1 by omega, Nat.add_sub_cancel]
  have hh := merger_summation N step d o q (hfirst j (mem_range.mp hj)) ho
  simp_rw [hshift] at hh
  refine Eq.trans ?_ hh
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [q, d, o]
  have hO (k : ℕ) : mergerOverlap u X' (fun _ => Z) k j = mergerJoint u X' (fun _ => Z) k j := rfl
  rw [hO]
  ring

end WindowRanks
