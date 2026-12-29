module

public import GeneralPosition.Original

@[expose] public section

namespace Cascade
namespace Bounds

theorem rank_cap {s N m : ℕ} (hs : s < m) (hn : m+1 ≤ N)
    (h : s*(s+1)*(N-s) ≤ (m-s)*(m-s+1)) : s*(s+1) ≤ m-s := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m-s+1 by omega)
  exact (Nat.mul_le_mul_left _ (show m-s+1 ≤ N-s by omega)).trans h

theorem basic {B N m X : ℕ} (hb : 1 ≤ B) (hm : B < m)
    (hx : X ≤ m-B) (hn : 4*m+2 ≤ 2*N+X)
    (hc : X*(N-B) ≤ (m-B)*(m-B+1)) :
    4*m*X + 2*m*B ≤ 2*m*m + X*X := by
  have hle : B ≤ N := by omega
  have h1 := Nat.mul_le_mul_left X hn
  have h3 := Nat.mul_le_mul_right (B-1) hx
  have he : X*(N-B) + X*B = X*N := by rw [← Nat.mul_add,Nat.sub_add_cancel hle]
  have hb' : B-1+1 = B := by omega
  have hz : m-B+B = m := by omega
  generalize m-B = z at *
  generalize B-1 = b at *
  nlinarith

theorem rational {m X : ℕ} (hm : 0 < m) (hx : X ≤ m)
    (h : 4*m*X ≤ 2*m*m + X*X) : 500*X < 293*m := by
  by_contra! hn
  have h3 := Nat.mul_le_mul_right (500*X - 293*m) hx
  rw [Nat.mul_sub,Nat.mul_sub] at h3
  have ha := Nat.mul_le_mul_left X hn
  have hb := Nat.mul_le_mul_left m hn
  nlinarith [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]

end Bounds

namespace Failure
variable {d r k : ℕ} (f : Failure d r k)

theorem pool_min : transverse f.X f.x + 1 ≤ f.U.ncard := by
  rw [f.count]
  have := f.double
  omega

theorem rank_cap (i : Fin r) :
    let s := rowRank (f.A i)
    s*(s+1) ≤ transverse f.X f.x - s :=
  Bounds.rank_cap (f.rank_lt i) f.pool_min (f.common i)

theorem certified_start :
    1707 * transverse f.X f.x < 1000 * (f.U.ncard - 1) ∧
    ∀ i, 500 * (rowRank (f.A i) * (rowRank (f.A i)+1)) < 293 * transverse f.X f.x := by
  obtain ⟨a,ha⟩ := f.row_positive
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => rowRank (f.A i))
    ⟨a,Finset.mem_univ _⟩
  let B := rowRank (f.A i)
  let m := transverse f.X f.x
  have hmax (j) : rowRank (f.A j) ≤ B := hi j (Finset.mem_univ _)
  have hb : 1 ≤ B := ha.trans_le (hmax a)
  have he := f.exit_max B hmax
  rw [Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (B+1) B] at he
  have hn : 4*m+2 ≤ 2*f.U.ncard + B*(B+1) := by
    rw [f.count]
    unfold m
    omega
  have hx : B*(B+1) ≤ m-B := f.rank_cap i
  have hs := Bounds.basic hb (f.rank_lt i) hx hn (f.common i)
  have ht := Bounds.rational (show 0 < m from by have := f.transverse_ge_two; unfold m; omega)
    (hx.trans (Nat.sub_le _ _)) (le_trans (Nat.le_add_right _ _) hs)
  change 1707*m < _ ∧ ∀ j, _ < 293*m
  refine ⟨by omega,fun j => lt_of_le_of_lt ?_ ht⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hmax j) (Nat.add_le_add_right (hmax j) _))

theorem transverse_ge_five : 5 ≤ transverse f.X f.x := by
  by_contra! h
  obtain ⟨a,ha⟩ := f.row_positive
  have hh (j) := f.certified_start.2 j
  have hm (j) : rowRank (f.A j) ≤ 1 := by
    by_contra! hn
    have := Nat.mul_le_mul (show 2 ≤ rowRank (f.A j) from hn)
      (show 3 ≤ rowRank (f.A j)+1 by omega)
    specialize hh j
    omega
  have he := f.exit_max 1 hm
  norm_num [Nat.choose] at he
  have hc := f.common a
  dsimp only at hc
  rw [show rowRank (f.A a) = 1 from le_antisymm (hm a) ha] at hc
  have hcount := f.count
  have hmin := f.transverse_ge_two
  have hz : transverse f.X f.x - 1 + 1 = transverse f.X f.x := by omega
  rw [hz] at hc
  have := Nat.mul_le_mul_right (transverse f.X f.x) (show transverse f.X f.x - 1 ≤ 3 by omega)
  have hcap := f.rank_cap a
  dsimp only at hcap
  rw [show rowRank (f.A a) = 1 from le_antisymm (hm a) ha] at hcap
  omega

include f in
theorem order_ge_fourteen : 14 ≤ r := by
  by_contra! hr
  obtain ⟨a,ha⟩ := f.row_positive
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => rowRank (f.A i))
    ⟨a,Finset.mem_univ _⟩
  let B := rowRank (f.A i)
  have hmax (j) : rowRank (f.A j) ≤ B := hi j (Finset.mem_univ _)
  have hsum : (∑ j, rowRank (f.A j)) ≤ 13*B := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmax j)).trans ?_
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hb : B ≤ 1
  · have he := f.exit_max 1 (fun j => (hmax j).trans hb)
    norm_num [Nat.choose] at he
    have := f.transverse_ge_five
    omega
  have h1 := f.certified_start.1
  rw [f.count] at h1
  have h2 : 500*(B*(B+1)) < 293*transverse f.X f.x := f.certified_start.2 i
  have h3 := Nat.mul_le_mul_left B (show 3 ≤ B+1 by omega)
  have := f.double
  omega

end Failure
end Cascade
