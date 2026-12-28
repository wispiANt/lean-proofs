module

public import BoundedClock

@[expose] public section

open Set MeasureTheory TwoColours
noncomputable section
namespace AllColours.Bounded

/-- Breakpoints in the original probability coordinate, including both tails. -/
structure Mesh where
  x : ℕ → ℝ
  n : ℕ
  zero : x 0 = 0
  last : x n = 1
  mono : Monotone x

namespace Mesh
variable (G : Mesh)

def InCell (i : ℕ) (v : ℝ) := G.x i < v ∧ v ≤ G.x (i+1)

lemma locate {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : ∃ i < G.n, G.InCell i v := by
  have h : ∃ i, v ≤ G.x i := ⟨G.n,G.last.symm ▸ hv.2.le⟩
  let j := Nat.find h
  have hj : v ≤ G.x j := Nat.find_spec h
  have hjn : j ≤ G.n := Nat.find_min' h (by rw [G.last]; exact hv.2.le)
  have hj0 : j ≠ 0 := by
    intro e
    rw [e,G.zero] at hj
    exact hv.1.not_ge hj
  exact ⟨j-1,by omega,lt_of_not_ge (Nat.find_min h (show j-1 < j by omega)),
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩

lemma order {i j : ℕ} {u v : ℝ} (hu : G.InCell i u) (hv : G.InCell j v)
    (h : u ≤ v) : i ≤ j := by
  by_contra! he
  exact hu.1.not_ge (h.trans (hv.2.trans (G.mono he)))

def cut (l p : ℝ) (k : ℕ) := max l (min p (G.x k))

lemma cut_mono (l p : ℝ) : Monotone (G.cut l p) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (G.mono h))

lemma inside {l p : ℝ} (h : l ≤ p) (k : ℕ) : G.cut l p k ∈ Icc l p :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

variable {l p : ℝ} {i j k : ℕ}

lemma sub (h : l ≤ p) (k : ℕ) : Icc (G.cut l p k) (G.cut l p (k+1)) ⊆ Icc l p :=
  Icc_subset_Icc (G.inside h k).1 (G.inside h (k+1)).2

lemma cell {v : ℝ} (hl : G.InCell i l) (hp : G.InCell j p)
    (hk : k ∈ Finset.Ico i (j+1)) (hv : v ∈ Ioo (G.cut l p k) (G.cut l p (k+1))) :
    G.InCell k v := by
  obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp hk
  have h1 : G.x k ≤ p := (G.mono (show k ≤ j by omega)).trans hp.1.le
  have h2 : l ≤ G.x (k+1) := hl.2.trans (G.mono (by omega))
  exact ⟨lt_of_le_of_lt (le_max_of_le_right (le_min h1 le_rfl)) hv.1,
    hv.2.le.trans (max_le h2 (min_le_right _ _))⟩

lemma sum_cells {f : ℝ → ℝ} (hl : G.InCell i l) (hp : G.InCell j p) (h : l ≤ p)
    (hi : IntegrableOn f (Icc l p)) :
    (∑ k ∈ Finset.Ico i (j+1), ∫ v in Icc (G.cut l p k) (G.cut l p (k+1)), f v) =
      ∫ v in Icc l p, f v := by
  have eq {x y : ℝ} (he : x ≤ y) :
      (∫ v in Icc x y, f v) = ∫ v in x..y, f v := by
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he]
  have h1 : G.cut l p i = l := max_eq_left ((min_le_right _ _).trans hl.1.le)
  have h2 : G.cut l p (j+1) = p := by rw [cut,min_eq_left hp.2,max_eq_right h]
  simp_rw [fun k => eq (G.cut_mono l p (Nat.le_succ k))]
  rw [intervalIntegral.sum_integral_adjacent_intervals_Ico
    (Nat.le_succ_of_le (G.order hl hp h)),h1,h2,eq h]
  exact fun k _ => (intervalIntegrable_iff_integrableOn_Icc_of_le
    (G.cut_mono l p (Nat.le_succ k))).mpr (hi.mono_set (G.sub h k))

end Mesh
end AllColours.Bounded
