module
public import FK.Columns

@[expose] public section
namespace FK.Finite

def chunks (P : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => join 128 256 (P a) (chunks P (a+1) m)

theorem read_chunks {P : ℕ → ℕ} {a m i : ℕ} (hi : i < 256*m) :
    row 128 (chunks P a m) i = row 128 (P (a + i/256)) (i%256) := by
  induction m generalizing i a with
  | zero => omega
  | succ m ih =>
    rw [chunks]
    by_cases h : i < 256
    · rw [row_low h,Nat.div_eq_of_lt h,add_zero,Nat.mod_eq_of_lt h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [row_high, ih (by omega),show a + (256+j)/256 = a+1+j/256 by omega,
        show (256+j)%256=j%256 by omega]

theorem read_codes {P : ℕ → ℕ} {n k m : ℕ} (hm : n.choose k ≤ 256*m)
    (he : codes n k = chunks P 0 m) {i : ℕ} (hi : i < n.choose k) :
    row 128 (codes n k) i = packed P i := by
  rw [he,read_chunks (hi.trans_le hm),zero_add,row,mul_comm 128]
  rfl

set_option maxHeartbeats 2000000 in
theorem code_digit {n a t : ℕ} (hn : n ≤ 19) (ha : a < n) (ht : t < n) :
    row 6 (code n a) t = if a ≤ t then 1 else 0 := by
  have check : ∀ i j l : Fin 20, j.val < i.val → l.val < i.val →
      row 6 (code i.val j.val) l.val = if j.val ≤ l.val then 1 else 0 := by decide +kernel
  exact check ⟨n,by omega⟩ ⟨a,by omega⟩ ⟨t,by omega⟩ ha ht

theorem row_cut {w m i v : ℕ} (h : w*(i+1) ≤ m) :
    row w (v % 2^m) i = row w v i := by
  have e : 2^(w*i)*2^w ∣ (2:ℕ)^m := by
    rw [← pow_add, ← Nat.mul_succ]
    exact pow_dvd_pow _ h
  simp only [row, Nat.shiftRight_eq_div_pow]
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self v,Nat.mod_mod_of_dvd _ e]

end FK.Finite
