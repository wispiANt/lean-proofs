module

public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- Mean of a cutoff capped at a fixed integer. -/
noncomputable def cappedMean (S : Finset Ω) (μ : Ω → ℝ) (X : Ω → ℤ) (c : ℤ) : ℝ :=
  ∑ x ∈ S, μ x * ((min (X x) c : ℤ) : ℝ)

/-- Independently round the cap to adjacent integers to realize any
mean between the artificial bottom and the mean of the uncapped law. -/
theorem randomized_cap_mean (S : Finset Ω) (μ : Ω → ℝ) (X : Ω → ℤ)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hX : ∀ x ∈ S, X x ∈ Set.Icc lo hi)
    (hnorm : ∑ x ∈ S, μ x = 1)
    (m : ℝ) (hlo : lo ≤ m) (hhi : m ≤ ∑ x ∈ S, μ x * X x) :
    ∃ c ∈ Icc lo hi, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (1-θ)*cappedMean S μ X c + θ*cappedMean S μ X (c+1) = m := by
  classical
  let F := cappedMean S μ X
  have hb : F lo = lo := by
    apply Eq.trans (sum_congr rfl (fun x hx => ?_))
    · rw [← sum_mul, hnorm, one_mul]
    · rw [min_eq_right (hX x hx).1]
  have ht : F hi = ∑ x ∈ S, μ x * X x :=
    sum_congr rfl fun x hx => by rw [min_eq_left (hX x hx).2]
  by_cases hEq : F hi = m
  · exact ⟨hi, mem_Icc.mpr ⟨hlohi, le_rfl⟩, 0, by simp, by simpa using hEq⟩
  · let C := (Icc lo hi).filter (fun z => F z ≤ m)
    have hC : C.Nonempty := ⟨lo, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hlohi⟩, hb ▸ hlo⟩⟩
    let c := C.max' hC
    have hc := mem_filter.mp (max'_mem C hC)
    have hci := mem_Icc.mp hc.1
    have hlt : c < hi := lt_of_le_of_ne hci.2 (fun h => hEq
      (le_antisymm (h ▸ hc.2) (ht.symm ▸ hhi)))
    have hm : m < F (c+1) := by
      by_contra! hh
      have hmem : c+1 ∈ C := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩
      have hle := le_max' C (c+1) hmem
      change c+1 ≤ c at hle
      omega
    have hgap : 0 < F (c+1) - F c := by linarith [hc.2]
    let θ := (m-F c)/(F (c+1)-F c)
    refine ⟨c, hc.1, θ, ⟨div_nonneg (by linarith [hc.2]) hgap.le,
      (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
    have he : θ * (F (c+1)-F c) = m-F c := div_mul_cancel₀ _ hgap.ne'
    change (1-θ)*F c+θ*F (c+1)=m
    linarith only [he, mul_sub θ (F (c+1)) (F c), sub_mul 1 θ (F c), one_mul (F c)]

/-- Single-crossing tail differences with the same total mass give
convex order for every nondecreasing increment sequence. -/
theorem single_crossing_tail_order (n k : ℕ) (jump difference : ℕ → ℝ)
    (hj : Monotone jump) (hpos : ∀ i ∈ range n, i < k → 0 ≤ difference i)
    (hneg : ∀ i ∈ range n, k ≤ i → difference i ≤ 0)
    (hzero : ∑ i ∈ range n, difference i = 0) :
    (∑ i ∈ range n, jump i * difference i) ≤ 0 := by
  have hpoint (i : ℕ) (hi : i ∈ range n) : jump i * difference i ≤ jump k * difference i := by
    by_cases hik : i < k
    · exact mul_le_mul_of_nonneg_right (hj hik.le) (hpos i hi hik)
    · have hki := not_lt.mp hik
      exact mul_le_mul_of_nonpos_right (hj hki) (hneg i hi hki)
  exact (sum_le_sum hpoint).trans_eq (by rw [← mul_sum, hzero, mul_zero])

/-- The randomized cap has the original upper tail below the lower cap
and zero tail above the upper cap. Thus if the original cutoff dominates
another law, a choice between c and c+1 can create only one crossing. -/
theorem randomized_cap_crossing (n c : ℕ) (surv target : ℕ → ℝ) (θ : ℝ)
    (hdom : ∀ i ∈ range n, target i ≤ surv i) (htarget : ∀ i ∈ range n, 0 ≤ target i) :
    let diff := fun i =>
      (if i ≤ c then surv i else if i = c+1 then θ*surv i else 0) - target i
    ∃ k : ℕ, (∀ i ∈ range n, i < k → 0 ≤ diff i) ∧
      (∀ i ∈ range n, k ≤ i → diff i ≤ 0) := by
  intro diff
  let k := if 0 ≤ diff (c+1) then c+2 else c+1
  have hlo (i : ℕ) (hi : i ∈ range n) (hic : i ≤ c) : 0 ≤ diff i := by
    simpa [diff, hic] using sub_nonneg.mpr (hdom i hi)
  have hhi (i : ℕ) (hi : i ∈ range n) (hic : c+1 < i) : diff i ≤ 0 := by
    have hh : ¬ i ≤ c := by omega
    have he : i ≠ c+1 := by omega
    simpa [diff, hh, he] using htarget i hi
  refine ⟨k, ?_⟩
  by_cases h : 0 ≤ diff (c+1)
  · rw [show k = c+2 by simp [k,h]]
    refine ⟨?_, fun i hi hik => hhi i hi (by omega)⟩
    intro i hi hik
    by_cases he : i = c+1
    · simpa [he] using h
    · exact hlo i hi (by omega)
  · rw [show k = c+1 by simp [k,h]]
    refine ⟨fun i hi hik => hlo i hi (by omega), ?_⟩
    intro i hi hik
    by_cases he : i = c+1
    · simpa [he] using le_of_lt (lt_of_not_ge h)
    · exact hhi i hi (by omega)

end WindowTree
