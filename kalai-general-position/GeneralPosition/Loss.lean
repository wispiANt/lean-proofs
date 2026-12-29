module

public import GeneralPosition.Sparse
public import GeneralPosition.Tail

@[expose] public section

open Finset Classical
namespace Cascade
noncomputable section

theorem weighted_cover {ι : Type} [DecidableEq ι] {J P B : Finset ι}
    (w : ι → ℝ) (n : ι → ℕ) {A C K : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hp : ∀ j ∈ J, j ∈ P → w j ≤ A) (hb : ∀ j ∈ B, w j ≤ C)
    (hr : ∀ j ∈ J \ (P ∪ B), w j ≤ K*n j) :
    ∑ j ∈ J, w j ≤ K*(↑(∑ j ∈ J \ (P ∪ B), n j) : ℝ) + P.card*A + B.card*C := by
  let T := J \ (P ∪ B)
  have he (j) (hj : j ∈ J) : w j ≤ (if j ∈ T then K*(n j:ℝ) else 0) +
      (if j ∈ P then A else 0) + (if j ∈ B then C else 0) := by
    by_cases h : j ∈ P
    · have hh := hp j hj h
      by_cases h' : j ∈ B <;> simp [T,h,h'] <;> linarith
    by_cases h' : j ∈ B
    · simpa [T,h,h'] using hb j h'
    simpa [T,h,h',hj] using hr j (by simp [hj,h,h'])
  have hh := sum_le_sum he
  simp only [sum_add_distrib,← sum_filter] at hh
  have ht : J.filter (· ∈ T) = T := by ext; simp [T]
  rw [ht,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum] at hh
  have hs (P : Finset ι) : (J.filter (· ∈ P)).card ≤ P.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  exact hh.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs P)) ha) _)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs B)) hc))

namespace Failure
variable {d r k : ℕ} (f : Failure d r k)

theorem exchange {P : Finset (Fin r)} {D A : Finset (Point d)} {i : Fin r}
    (hi : i ∉ P) (hd : D ⊆ f.pool) (ha : A ⊆ f.pool \ D)
    (hA : Row.Input f.x (f.support i) A)
    (J : Finset (Fin r)) {q u h : ℕ}
    (hj : ∀ j ∈ J, f.rank i ≤ f.rank j ∧ f.rank j ≤ q)
    (hp : P.card ≤ h) (hu : (D ∪ A).card ≤ u) (hu' : 1 ≤ u)
    (hm : u*q ≤ transverse f.X f.x) (hs : u+q ≤ transverse f.X f.x)
    (w : Fin r → ℝ) {a b K : ℝ} (ha' : 0 ≤ a) (hb' : 0 ≤ b)
    (hpa : ∀ j ∈ J, j ∈ insert i P → w j ≤ a)
    (hpb : ∀ j ∈ J, w j ≤ b)
    (hr : ∀ j ∈ J, j ∉ insert i P → f.Unblocked (D ∪ A) j →
      w j ≤ K*(f.release (insert i P) (D ∪ A) j).card) :
    ∃ N : ℕ, f.rank i * ((f.pool \ D).card + N) ≤
      min ((f.release P D i).card*((f.release P D i).card-1))
        (Scalar.cap (transverse f.X f.x) (f.rank i)) ∧
      ∑ j ∈ J, w j ≤ K*N + (↑(h+1) : ℝ)*a + (↑(u-1) : ℝ)*b := by
  let B := J.filter fun j => ¬ f.Unblocked (D ∪ A) j
  let P' := insert i P
  let T := J \ (P' ∪ B)
  have hl : B.card < u := by
    apply f.sparse _ q _ hu' hu (by rwa [mul_comm]) (by rwa [add_comm])
    intro j h
    exact ⟨(hj j (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have ht (j) (h : j ∈ T) : j ∈ J ∧ j ∉ P' ∧ f.Unblocked (D ∪ A) j := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp h
    exact ⟨hj,fun h => hn (mem_union_left _ h),
      by_contra fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hj,h⟩))⟩
  let n := fun j => (f.release P' (D ∪ A) j).card
  refine ⟨∑ j ∈ T, n j,f.path_step P D i hi hd ha hA T (fun j hh =>
    ⟨fun he => (ht j hh).2.1 (he ▸ mem_insert_self ..),(hj j (ht j hh).1).1⟩),?_⟩
  have hh := weighted_cover (B := B) (K := K) w n ha' hb' hpa
    (fun j h => hpb j (mem_filter.mp h).1)
    (fun j h => hr j (ht j h).1 (ht j h).2.1 (ht j h).2.2)
  have hc : P'.card ≤ h+1 := (card_insert_le _ _).trans (by omega)
  exact hh.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ha') _)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show B.card ≤ u-1 by omega)) hb'))

end Failure
end
end Cascade
