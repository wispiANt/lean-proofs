module

public import EF.Caps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Rank comparison adapted from ThreeWise.Balance. Balancing uses a descent
on squared caps and works for any number of factors. -/
open Finset
namespace EF
variable {r m a b : ℕ}

def volume (m a : ℕ) := S (1 : ℕ) m a

theorem volume_eq (m a : ℕ) : volume m a = ∑ j ∈ range (a+1), m.choose j := by
  simp [volume,S]

theorem volume_pos (m a : ℕ) : 0 < volume m a := by
  rw [volume_eq]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩

theorem volume_succ (m a : ℕ) :
    volume m (a+1) = volume m a + m.choose (a+1) := by
  rw [volume_eq,volume_eq,sum_range_succ]

private theorem rank_ratio (m a : ℕ) :
    volume m a * (m-a) < volume m (a+1) * (a+1) := by
  rw [volume_eq,volume_eq,sum_range_succ' (fun i => m.choose i) (a+1),
    show m.choose 0 = 1 by simp,add_mul,one_mul]
  apply lt_of_le_of_lt _ (Nat.lt_add_of_pos_right (Nat.succ_pos _))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (show i ≤ a by omega) m)).trans
    ((Nat.choose_succ_right_eq m i).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem strict_ratio (hab : a < b) (hb : b ≤ m) :
    volume m a * m.choose (b+1) < volume m b * m.choose (a+1) := by
  induction b with
  | zero => omega
  | succ i ih =>
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (i+2))
    rw [mul_assoc,Nat.choose_succ_right_eq m (i+1), ← mul_assoc]
    have h1 : volume m a * m.choose (i+1) ≤ volume m i * m.choose (a+1) := by
      rcases (show a ≤ i by omega).eq_or_lt with he|he
      · rw [he]
      exact (ih he (by omega)).le
    have h2 := rank_ratio m i
    have h3 : volume m i * (m-(i+1)) < volume m (i+1)*(i+2) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega))
        (h2.trans_le (Nat.mul_le_mul_left _ (by omega)))
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
    rw [mul_right_comm, mul_right_comm (volume m (i+1))]
    exact Nat.mul_lt_mul_of_pos_right h3 (Nat.choose_pos (by omega))

theorem balance_pair (hab : a+1 < b) (hb : b ≤ m) :
    volume m a * volume m b < volume m (a+1) * volume m (b-1) := by
  have h := strict_ratio (show a < b-1 by omega) (show b-1 ≤ m by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he : volume m b = volume m (b-1) + m.choose b := by
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using volume_succ m (b-1)
  rw [volume_succ,he,mul_add,add_mul,mul_comm (m.choose _)]
  exact Nat.add_lt_add_left h _

private theorem two_out {R : Type} [CommMonoid R] (f : Fin r → R)
    {i j : Fin r} (hne : i ≠ j) :
    (∏ k, f k) = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [mul_assoc,mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ _)]

private theorem sum_two (f : Fin r → ℕ) {i j : Fin r} (hne : i ≠ j) :
    (∑ k, f k) = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem improve_caps (a : Fin r → ℕ) (hm : ∑ i, a i ≤ m)
    (h : ¬ Balanced (∑ i, a i) a) :
    ∃ b : Fin r → ℕ, (∑ i, b i) = ∑ i, a i ∧
      (∑ i, b i * b i) < (∑ i, a i * a i) ∧
      (∏ i, volume m (a i)) < ∏ i, volume m (b i) := by
  simp only [Balanced,true_and,not_forall,not_le] at h
  obtain ⟨j,i,hij⟩ := h
  have hn : i ≠ j := by rintro rfl; omega
  let b := Function.update (Function.update a i (a i+1)) j (a j-1)
  have bi : b i = a i+1 := by simp [b,hn]
  have bj : b j = a j-1 := by simp [b]
  have rest (k) (hk : k ∈ (univ.erase i).erase j) : b k = a k := by
    simp only [mem_erase] at hk
    simp [b,hk.1,hk.2.1]
  refine ⟨b,?_,?_,?_⟩
  · rw [sum_two b hn,sum_two a hn,bi,bj,sum_congr rfl rest]
    exact congrArg (fun z => z + ((univ.erase i).erase j).sum a) (by omega)
  · rw [sum_two (fun k => b k * b k) hn,sum_two (fun k => a k * a k) hn,bi,bj,
      sum_congr rfl (fun k hk => congrArg (fun x => x*x) (rest k hk))]
    have e : a j * a j = (a j-1+1)*(a j-1+1) := by rw [Nat.sub_add_cancel (by omega)]
    rw [e]
    simp only [add_mul,mul_add,one_mul,mul_one]
    omega
  · rw [two_out (fun k => volume m (a k)) hn,two_out (fun k => volume m (b k)) hn,bi,bj,
      prod_congr rfl (fun k hk => congrArg (volume m) (rest k hk))]
    rw [sum_two a hn] at hm
    apply Nat.mul_lt_mul_of_pos_right (balance_pair hij (by omega))
    exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => (volume_pos _ _).ne')

theorem balanced_domination (hr : 0 < r) (a : Fin r → ℕ) (hm : ∑ i, a i ≤ m) :
    ∃ b : Fin r → ℕ, Balanced (∑ i, a i) b ∧
      (∏ i, volume m (a i)) ≤ (∏ i, volume m (b i)) ∧
      ((∏ i, volume m (a i)) = (∏ i, volume m (b i)) → Balanced (∑ i, a i) a) := by
  by_cases h : Balanced (∑ i, a i) a
  · exact ⟨a,h,le_rfl,fun _ => h⟩
  obtain ⟨b,hs,hd,hlt⟩ := improve_caps a hm h
  obtain ⟨c,hc,hbc,_⟩ := balanced_domination hr b (hs.trans_le hm)
  rw [hs] at hc
  exact ⟨c,hc,(hlt.trans_le hbc).le,fun he => False.elim ((hlt.trans_le hbc).ne he)⟩
termination_by ∑ i, a i * a i
end EF
