module

public import EvenHulls.CutsPath

@[expose] public section
noncomputable section
namespace EvenHulls.Fan
open Set MeasureTheory
variable {ι : Type*}

/-- A sum of projected widths of a convex hull is bounded by a sum over
any closed walk generating it. -/
theorem sum_width_upper {n : ℕ} {x : ℕ → Point} (hn : 0 < n) (hc : x n = x 0)
    {K : Set Point} (hK : convexHull ℝ (x '' Iio n) = K)
    (S : Finset ι) (L : ι → Point →ₗ[ℝ] ℝ) (B : Point → ℝ)
    (hB : ∀ z, (∑ i ∈ S, |L i z|) / 2 = B z) :
    ∑ i ∈ S, volume.real (L i '' K) ≤ ∑ j ∈ Finset.range n, B (x (j+1) - x j) := by
  rw [← hK]
  refine le_trans (Finset.sum_le_sum (fun i _ => width_upper hn hc
    (d := fun j => x (j+1) - x j) (fun _ _ => rfl) (L i))) (le_of_eq ?_)
  rw [← Finset.sum_div,Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => hB _

theorem sum_width_lower {s m : ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (S : Finset ι) (L : ι → Point →ₗ[ℝ] ℝ) (B : Point → ℝ)
    (hB : ∀ z, (∑ i ∈ S, |L i z|) / 2 = B z) :
    (∑ j, B (stepDir (f j))) + B (pathCenter f s) ≤
    ∑ i ∈ S, volume.real (L i '' convexHull ℝ (range fun j : Fin (s+1) => pathCenter f j)) := by
  have he : (range fun i : Fin (s+1) => pathCenter f i) = pathCenter f '' Iic s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
  rw [he]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => path_width_lower hmono (L i)))
  rw [← Finset.sum_div, Finset.sum_add_distrib, add_div, hB, Finset.sum_comm,
    Finset.sum_div]
  simp_rw [hB]

theorem det_width_upper {n : ℕ} {x : ℕ → Point} (hn : 0 < n) (hc : x n = x 0)
    {K : Set Point} (hK : convexHull ℝ (x '' Iio n) = K)
    (S : Finset ι) (e : ι → Point) (B : Point → ℝ)
    (hB : ∀ z, (∑ i ∈ S, |det (e i) z|) / 2 = B z) :
    ∑ i ∈ S, volume.real ((fun y => det (e i) y) '' K) ≤ ∑ j ∈ Finset.range n, B (x (j+1) - x j) :=
  sum_width_upper hn hc hK S (fun i => normal (e i)) B hB

theorem det_width_lower {s m : ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (S : Finset ι) (e : ι → Point) (B : Point → ℝ)
    (hB : ∀ z, (∑ i ∈ S, |det (e i) z|) / 2 = B z) :
    (∑ j, B (stepDir (f j))) + B (pathCenter f s) ≤
    ∑ i ∈ S, volume.real ((fun y => det (e i) y) ''
      convexHull ℝ (range fun j : Fin (s+1) => pathCenter f j)) :=
  sum_width_lower hmono S (fun i => normal (e i)) B hB

end EvenHulls.Fan

