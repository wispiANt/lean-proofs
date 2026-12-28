module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- The smallest grid prefix whose cumulative price is at least one half
has at most one half of the price strictly on either side. -/
theorem finite_prefix_median (G : Finset ℕ) (p : G → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hSum : ∑ v, p v = 1) :
    ∃ m ∈ G, (∑ v ∈ (univ : Finset G).filter (fun v : G => v.val < m), p v) ≤ 1/2 ∧
      (∑ v ∈ (univ : Finset G).filter (fun v : G => m < v.val), p v) ≤ 1/2 := by
  classical
  let F (m : ℕ) := ∑ v ∈ (univ : Finset G).filter (fun v : G => v.val ≤ m), p v
  let C := G.filter (fun m => 1/2 ≤ F m)
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with rfl | hn
    · simp at hSum
    · exact hn
  have hC : C.Nonempty := by
    let M := G.max' hG
    have hh : (univ : Finset G).filter (fun v : G => v.val ≤ M)=univ := by
      apply filter_true_of_mem
      exact fun v _ => le_max' _ _ v.2
    exact ⟨M,mem_filter.mpr ⟨max'_mem _ _,by unfold F; rw [hh,hSum]; norm_num⟩⟩
  let m := C.min' hC
  have hm : m ∈ C := min'_mem _ _
  obtain ⟨hmG,hmF⟩ := mem_filter.mp hm
  refine ⟨m,hmG,?_,?_⟩
  · let S := G.filter (· < m)
    rcases S.eq_empty_or_nonempty with he | hS
    · have hEmpty : (univ : Finset G).filter (fun v : G => v.val < m)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh : v.val ∈ S := mem_filter.mpr ⟨v.2,(mem_filter.mp hv).2⟩
        simpa [he] using hh
      rw [hEmpty,sum_empty]
      norm_num
    · let j := S.max' hS
      have hj : j ∈ S := max'_mem _ _
      have hEq : (univ : Finset G).filter (fun v : G => v.val < m) =
          univ.filter (fun v : G => v.val ≤ j) := by
        ext v
        simp only [mem_filter,mem_univ,true_and]
        constructor
        · intro hv
          exact le_max' _ _ (mem_filter.mpr ⟨v.2,hv⟩)
        · intro hv
          exact hv.trans_lt (mem_filter.mp hj).2
      have hNot : ¬ 1/2 ≤ F j := by
        intro h
        have hjC : j ∈ C := mem_filter.mpr ⟨(mem_filter.mp hj).1,h⟩
        exact (not_lt_of_ge (min'_le _ _ hjC)) (mem_filter.mp hj).2
      rw [hEq]
      exact (lt_of_not_ge hNot).le
  · have hh := sum_filter_add_sum_filter_not (s := (univ : Finset G))
      (p := fun v : G => v.val ≤ m) (f := p)
    simp only [not_le,hSum] at hh
    change F m + (∑ v ∈ (univ : Finset G).filter (fun v : G => m < v.val), p v)=1 at hh
    linarith only [hh,hmF]

end Window.Recover
