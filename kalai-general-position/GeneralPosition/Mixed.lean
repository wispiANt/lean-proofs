module

public import GeneralPosition.First

@[expose] public section

open Finset
namespace Cascade.Failure
open Scalar
variable {d r k : ℕ} (f : Failure d r k)
  {a b q n B T P F Z num den E : ℕ} {z : ℕ → ℝ}

theorem high_release {j : Fin r} (hj : q+1 ≤ f.rank j) (hb : f.rank j ≤ B)
    (hn : n ≤ f.U.ncard) {A : Finset (Point d)} (ha : A ⊆ f.pool)
    {i : Fin r} (hi : j ∉ ({i} : Finset _)) (hs : A.card = f.rank i+1)
    (hu : f.Unblocked A j) (he : E*E ≤ (q+1)*(q+2)*(n-f.rank i-1-B)) :
    E ≤ (f.release {i} A j).card := by
  have h := (f.path_common {i} A j hi ha hu).trans (min_le_left _ _)
  rw [card_sdiff_of_subset ha,hs,show f.pool.card = f.U.ncard from
    (Set.ncard_eq_toFinset_card _ f.finite).symm] at h
  have hl := he.trans ((Nat.mul_le_mul (Nat.mul_le_mul hj (Nat.add_le_add_right hj 1))
    (show n-f.rank i-1-B ≤ f.U.ncard-(f.rank i+1)-f.rank j by omega)).trans h)
  have hh := hl.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  by_contra! hlt
  exact (not_lt_of_ge hh) (Nat.mul_self_lt_mul_self hlt)

theorem mixed (ha : a ≤ transverse f.X f.x) (hb : transverse f.X f.x ≤ b)
    (hn : n ≤ f.U.ncard) (hr : ∀ i, f.rank i ≤ B) (hz : Profile f.rank q Z z)
    (hd : f.Depth q z 1 F) {i : Fin r} (hi : i ∈ low f.rank q 1)
    (h1 : (f.rank i+1)*B ≤ a) (h2 : f.rank i+1+B ≤ a)
    (he : E*E ≤ (q+1)*(q+2)*(n-f.rank i-1-B)) :
    let s := f.rank i
    let M := min (F*Z) (E*scale*scale)
    ∃ N : ℕ, s*(n+N) ≤ cap b s ∧
      (F:ℝ)*(∑ j ∈ low f.rank q s, z (f.rank j)) + (f.above (q+1)).card*(M:ℝ) ≤
        (scale:ℝ)^2*N + ↑(F*Z : ℕ) + (s:ℝ)*↑(F*Z : ℕ) := by
  classical
  let s := f.rank i
  let M := min (F*Z) (E*scale*scale)
  let J := low f.rank q s
  let K := f.above (q+1)
  let w := fun j => if f.rank j ≤ q then (F:ℝ)*z (f.rank j) else (M:ℝ)
  obtain ⟨hsi,hiq⟩ := (mem_low _ _).mp hi
  obtain ⟨A,hA,hc⟩ := f.unblocked i
  have hs : A.card = s+1 := hc.1.trans (by rw [(f.row i).supp.rank,f.coe_support];rfl)
  have hp : A ⊆ f.pool := hA.trans sdiff_subset
  have hj (j) (hj : j ∈ J ∪ K) : s ≤ f.rank j ∧ f.rank j ≤ B := by
    refine ⟨?_,hr j⟩
    rcases mem_union.mp hj with h|h
    · exact ((mem_low _ _).mp h).1
    exact hiq.trans (Nat.le_of_succ_le (mem_filter.mp h).2)
  have hw (j) (h : j ∈ J ∪ K) : w j ≤ ↑(F*Z : ℕ) := by
    unfold w
    split
    · rename_i h'
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hz.le _ (hsi.trans (hj j h).1) h') (by positivity)
    exact Nat.cast_le.mpr (min_le_left _ _)
  have hh (j) (h : j ∈ J ∪ K) (hji : j ∉ ({i} : Finset _)) (hu : f.Unblocked A j) :
      w j ≤ (scale:ℝ)^2*(f.release {i} A j).card := by
    unfold w
    split
    · rename_i hq
      apply hd j ((mem_low _ _).mpr ⟨hsi.trans (hj j h).1,hq⟩) _ _ (by simp) _ hji hp _ hu
      · simpa using (hj j h).1
      rw [hs,one_mul]
      exact Nat.add_le_add_right (hj j h).1 _
    rename_i hq
    have hl := f.high_release (Nat.lt_of_not_ge hq) (hr j) hn hp hji hs hu he
    have hm : M ≤ scale^2*(f.release {i} A j).card :=
      (min_le_right _ _).trans (by rw [mul_assoc,sq,mul_comm E];exact Nat.mul_le_mul_left _ hl)
    exact_mod_cast hm
  obtain ⟨N,hN,hW⟩ := f.exchange (P := ∅) (D := ∅) (i := i) (by simp) (by simp)
    hA hc (J ∪ K) hj (h := 0) (by simp) (u := s+1) (by simp [hs]) (by omega)
    (h1.trans ha) (h2.trans ha) w (a := ↑(F*Z : ℕ)) (b := ↑(F*Z : ℕ))
    (K := (scale:ℝ)^2) (by positivity) (by positivity) (fun j h _ => hw j h) hw
    (by simpa using hh)
  have hjk : Disjoint J K := disjoint_left.mpr fun j h h' =>
    (Nat.not_succ_le_self q) ((mem_filter.mp h').2.trans ((mem_low _ _).mp h).2)
  have hJ : ∑ j ∈ J, w j = (F:ℝ)*∑ j ∈ J, z (f.rank j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j h => ite_eq_left ((mem_low _ _).mp h).2
  have hK : ∑ j ∈ K, w j = K.card*(M:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun j h => ite_eq_right (Nat.not_le.mpr (mem_filter.mp h).2)
  rw [sum_union hjk,hJ,hK] at hW
  refine ⟨N,?_,by simpa only [Nat.zero_add,Nat.cast_one,one_mul,Nat.add_sub_cancel] using hW⟩
  rw [sdiff_empty,show f.pool.card = f.U.ncard from
    (Set.ncard_eq_toFinset_card _ f.finite).symm] at hN
  have hle := Nat.sub_le_sub_right hb s
  exact (Nat.mul_le_mul_left s (Nat.add_le_add_right hn _)).trans
    ((hN.trans (min_le_right _ _)).trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle _)))

end Cascade.Failure
