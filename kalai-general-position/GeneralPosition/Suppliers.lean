module

public import GeneralPosition.Total
public import GeneralPosition.Joint

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Two Scalar
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)
    (P : Finset (Fin r)) (D : Finset (Point d)) {K s : ℕ}

def ready (s : ℕ) := (low f.rank 6 s).filter fun j => j ∉ P ∧ f.Unblocked D j

theorem ready_count (hp : P.card ≤ K) (hd : D.card ≤ 7*K)
    (hm : 400000*K ≤ 14*transverse f.X f.x) (hk : 1 ≤ K) {i : ℕ}
    (hi : s ≤ i) (hi' : i ≤ 6) :
    f.kept K i ≤ ((f.ready P D s).filter fun j => f.rank j = i).card := by
  let J := univ.filter fun j => f.rank j = i
  let B := J.filter fun j => ¬f.Unblocked D j
  have hb : B.card < 7*K := by
    apply f.sparse D 6 _ (by omega) hd (by omega) (by omega)
    intro j hj
    obtain ⟨h,hb⟩ := mem_filter.mp hj
    exact ⟨(mem_filter.mp h).2.trans_le hi',hb⟩
  have hsub : J \ (P ∪ B) ⊆ (f.ready P D s).filter fun j => f.rank j = i := by
    intro j hj
    obtain ⟨h,hn⟩ := mem_sdiff.mp hj
    have he := (mem_filter.mp h).2
    have hu : f.Unblocked D j :=
      by_contra fun h' => hn (mem_union_right _ (mem_filter.mpr ⟨h,h'⟩))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_low _ _).mpr (by rw [he]; exact ⟨hi,hi'⟩),
      fun h => hn (mem_union_left _ h),hu⟩,he⟩
  have hs := (le_card_sdiff (P ∪ B) J).trans (card_le_card hsub)
  have hc := card_union_le P B
  apply max_le (by positivity)
  rw [sub_le_iff_le_add]
  change (J.card:ℝ) ≤ _
  exact_mod_cast (show J.card ≤ ((f.ready P D s).filter fun j => f.rank j = i).card + 8*K
    by omega)

theorem ready_sum (hp : P.card ≤ K) (hd : D.card ≤ 7*K)
    (hm : 400000*K ≤ 14*transverse f.X f.x) (hk : 1 ≤ K)
    (x : ℕ → ℝ) (hn : ∀ i, 0 ≤ x i) :
    ∑ i ∈ Icc s 6, f.kept K i*x i ≤ ∑ j ∈ f.ready P D s, x (f.rank j) := by
  let J := f.ready P D s
  calc
    _ ≤ ∑ i ∈ Icc s 6, ∑ j ∈ J, if f.rank j = i then x i else 0 := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (f.ready_count P D hp hd hm hk (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) (hn i)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have h := (mem_low _ _).mp (mem_filter.mp hj).1
      rw [sum_ite_eq,ite_eq_left (mem_Icc.mpr h)]

def Supply (K : ℕ) :=
  ∀ P : Finset (Fin r), ∀ D ⊆ f.pool, P.card ≤ K → (∀ i ∈ P, f.rank i ≤ 6) →
    D.card ≤ 7*K → bonus (f.seven K) (f.higher K) ≤
      ∑ j ∈ f.above 7, ((f.joint P D j).card:ℝ)

end
end Cascade.Failure
