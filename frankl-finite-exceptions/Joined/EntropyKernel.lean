module

public import Joined.EntropyLemmas

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Entropy cannot increase under a finite stochastic kernel with the same
conditional law under both input distributions. This applies when forgetting
order and when passing a finite subset through a thinning kernel. -/
theorem entropy_kernel_data_processing {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (p q : α → ℝ) (K : α → β → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hK : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j)
    (hKsum : ∀ i ∈ s, ∑ j ∈ t, K i j = 1)
    (hsupp : ∀ i ∈ s, 0 < p i → 0 < q i) :
    relativeEntropy t (fun j => ∑ i ∈ s, p i * K i j)
      (fun j => ∑ i ∈ s, q i * K i j) ≤ relativeEntropy s p q := by
  classical
  by_cases hs : s.Nonempty
  · let P (ij : α × β) := p ij.1 * K ij.1 ij.2
    let Q (ij : α × β) := q ij.1 * K ij.1 ij.2
    have h := entropy_data_processing (s ×ˢ t) Prod.snd P Q
      (fun ij hij => mul_nonneg (hp _ (mem_product.mp hij).1)
        (hK _ (mem_product.mp hij).1 _ (mem_product.mp hij).2))
      (fun ij hij => mul_nonneg (hq _ (mem_product.mp hij).1)
        (hK _ (mem_product.mp hij).1 _ (mem_product.mp hij).2))
      (by
        rintro ⟨i,j⟩ hij hpos
        obtain ⟨hi,hj⟩ := mem_product.mp hij
        change 0 < p i * K i j at hpos
        rcases mul_pos_iff.mp hpos with ⟨hi',hj'⟩ | ⟨_,hj'⟩
        · exact mul_pos (hsupp i hi hi') hj'
        · exact False.elim ((not_lt_of_ge (hK i hi j hj)) hj'))
    have himg : (s ×ˢ t).image Prod.snd = t := by
      ext j
      simp [Finset.Nonempty] at hs
      simpa using (fun _ => hs)
    have hfiber (g : α × β → ℝ) (j : β) (hj : j ∈ t) :
        (∑ ij ∈ (s ×ˢ t).filter (fun ij => ij.2 = j), g ij) =
          ∑ i ∈ s, g (i,j) := by
      rw [sum_filter, sum_product]
      exact sum_congr rfl fun i _ => by simp [hj]
    rw [himg] at h
    have hlhs : relativeEntropy t
        (fun j => ∑ ij ∈ (s ×ˢ t).filter (fun ij => ij.2 = j), P ij)
        (fun j => ∑ ij ∈ (s ×ˢ t).filter (fun ij => ij.2 = j), Q ij) =
      relativeEntropy t (fun j => ∑ i ∈ s, p i * K i j)
        (fun j => ∑ i ∈ s, q i * K i j) := by
      unfold relativeEntropy
      exact sum_congr rfl fun j hj => by
        dsimp only
        rw [hfiber P j hj, hfiber Q j hj]
    have hrhs : relativeEntropy (s ×ˢ t) P Q = relativeEntropy s p q := by
      unfold relativeEntropy
      rw [sum_product]
      refine sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ j ∈ t, K i j * (p i * Real.log (p i / q i)) := by
          refine sum_congr rfl fun j hj => ?_
          by_cases hz : K i j = 0
          · simp [P,Q,hz]
          · simp only [P,Q,mul_div_mul_right _ _ hz]
            ring
        _ = _ := by rw [← sum_mul, hKsum i hi, one_mul]
    simpa only [hlhs, hrhs] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, relativeEntropy]

end WindowCompare
