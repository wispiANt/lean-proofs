module

public import EF.Blocks

@[expose] public section

open Finset
namespace EF.Steps
variable {n a j r t l : ℕ}

theorem interior (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : 0 < j) (hj : j < r)
    (h : val r t a (j-1) ≤ val r t a j) : val r t a j < val r t a (j+1) := by
  have he := transition (a := a) (t := t) (show j-1 < r by omega)
  rw [Nat.sub_add_cancel hp] at he
  have h1 : (1:ℝ) ≤ 2^r * ratio r t a (j-1) := by
    apply le_of_mul_le_mul_left _ (val_pos r t a (j-1))
    rw [mul_one,← he]
    exact_mod_cast h
  have hh := ratios_increase (a := a) hr ht (show j-1+2 ≤ r by omega)
  rw [Nat.sub_add_cancel hp] at hh
  have h2 := h1.trans_lt (mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ) < 2^r))
  have h3 := lt_mul_of_one_lt_right (val_pos r t a j) h2
  rw [← transition hj] at h3
  exact_mod_cast h3

theorem endpoints (hr : 3 ≤ r) (ht : 1 ≤ t) (hj : j ≤ r) :
    val r t a j ≤ max (val r t a 0) (val r t a r) := by
  obtain ⟨k,hk,hh⟩ := exists_max_image (range (r+1)) (val r t a) ⟨0,by simp⟩
  rw [mem_range] at hk
  apply le_trans (hh j (mem_range.mpr (by omega)))
  by_cases hz : k = 0
  · rw [hz]; exact le_max_left _ _
  by_cases he : k = r
  · rw [he]; exact le_max_right _ _
  exact False.elim ((hh (k+1) (mem_range.mpr (by omega))).not_gt
    (interior hr ht (by omega) (by omega) (hh (k-1) (mem_range.mpr (by omega)))))

theorem radius_le (hr : 0 < r) (ha : r*a ≤ n-t) :
    2^(n-t-r*a) * ThreeWise.S (t+r*a) a ≤ D r n t := by
  have he : a ≤ (n-t)/r := (Nat.le_div_iff_mul_le hr).mpr (by rwa [Nat.mul_comm])
  have h := le_sup (s := range ((n-t)/r+1)) (f := single (1 : ℕ) r n t)
    (mem_range.mpr (Nat.lt_succ_iff.mpr he))
  simpa [D,single,S,ThreeWise.S] using h

theorem block_bound (hr : 3 ≤ r) (ht : 1 ≤ t) (ha : r*(a+1) ≤ n-t) (hj : j ≤ r) :
    (2^r)^(n-t-r*(a+1)) * val r t a j ≤ D r n t ^ r := by
  refine (Nat.mul_le_mul_left _ (endpoints hr ht hj)).trans ?_
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  apply max_le
  · have h := Nat.pow_le_pow_left (radius_le (by omega) ha) r
    simpa only [val,Nat.sub_zero,pow_zero,mul_one,one_mul,mul_pow,
      ← pow_mul,Nat.mul_comm r (n-t-r*(a+1))] using h
  · have hh : r*(a+1) = r*a+r := by rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.pow_le_pow_left (radius_le (r := r) (n := n) (t := t)
      (by omega) (show r*a ≤ n-t by omega)) r
    simp only [val,Nat.sub_self,pow_zero,mul_one,
      show t+r*(a+1)-r = t+r*a by omega,← mul_assoc,← pow_add,
      show n-t-r*(a+1)+r = n-t-r*a by omega]
    rwa [mul_pow,← pow_mul,Nat.mul_comm (n-t-r*a),pow_mul] at h

theorem score_le (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (hdiv : r ∣ (n-t)) (hl : l ≤ n-t) :
    score (1 : ℕ) r n t l ≤ D r n t ^ r := by
  let a := (n-t-l)/r
  let h := (n-t-l)%r
  have eq : r*a + h = n-t-l := Nat.div_add_mod _ _
  have hlt : h < r := Nat.mod_lt _ (by omega)
  have he : score (1 : ℕ) r n t l =
      2^(r*l) * ThreeWise.S (n-l) a ^ (r-h) * ThreeWise.S (n-l) (a+1) ^ h := by
    simp [score,S,ThreeWise.S,a,h]
  rw [he]
  by_cases hz : h = 0
  · have h1 := Nat.pow_le_pow_left (radius_le (r := r) (n := n) (t := t)
      (by omega) (show r*a ≤ n-t by omega)) r
    rw [mul_pow,← pow_mul,show n-t-r*a = l by omega,Nat.mul_comm l r,
      show t+r*a = n-l by omega] at h1
    simpa [hz] using h1
  obtain ⟨b,hb⟩ := hdiv
  have he' : r*(a+1) = r*a+r := by rw [Nat.mul_add,Nat.mul_one]
  have hle : r*(a+1) ≤ n-t := by
    have h : a < b := lt_of_mul_lt_mul_left (by omega : r*a < r*b) (Nat.zero_le _)
    exact (Nat.mul_le_mul_left r h).trans_eq hb.symm
  have hh := block_bound hr ht hle (show r-h ≤ r by omega)
  simp only [val,show t+r*(a+1)-(r-h) = n-l by omega,show r-(r-h) = h by omega,
    ← mul_assoc,← pow_add,show n-t-r*(a+1)+(r-h) = l by omega] at hh
  rwa [← pow_mul] at hh

theorem maximum_le (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (hdiv : r ∣ (n-t)) : M r n t ≤ D r n t ^ r := by
  apply Finset.sup_le
  intro l hl
  exact score_le hr ht hn hdiv (Nat.lt_succ_iff.mp (mem_range.mp hl))
end EF.Steps
