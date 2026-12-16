module
public import FK.Chunks
public import FK.FiniteBits
public import FK.Prefix
public import FK.ShiftedUpper

@[expose] public section
open Finset UniformEMC
namespace FK.Finite
variable {n k : ℕ}

private theorem dig_row (w v i : ℕ) : dig w v i = row w v i := by rw [row,Nat.shiftRight_eq_div_pow,dig]

theorem sum_digit (hn : n ≤ 19) (X : Finset (Fin n)) :
    ∀ t < n, row 6 (∑ x ∈ X, code n x.val) t = «prefix» X t := by
  induction X using Finset.induction_on with
  | empty => simp [row, «prefix»]
  | @insert a X ha ih =>
    intro t ht
    rw [sum_insert ha]
    have hd (j : ℕ) (hj : j ≤ t) : dig 6 (code n a.val) j +
        dig 6 (∑ x ∈ X, code n x.val) j < 2^6 := by
      have h := hj.trans_lt ht
      simp only [dig_row]
      rw [code_digit hn a.isLt h,ih j h]
      have hc : «prefix» X j ≤ n := by simpa [«prefix»] using card_le_univ (X.filter fun x => x.val ≤ j)
      split <;> omega
    have he := dig_add hd
    simp only [dig_row] at he
    rw [he,code_digit hn a.isLt ht,ih t ht]
    simp only [«prefix», card_filter, sum_insert ha]

def indexed (n k : ℕ) (P : ℕ → ℕ) (X : Finset (Fin n)) (i : ℕ) : Prop :=
  i < n.choose k ∧ ∀ t < n, pref P i t = «prefix» X t

theorem index_exists {m : ℕ} {P : ℕ → ℕ} (hn : n ≤ 19)
    (hm : n.choose k ≤ 256*m) (he : codes n k = chunks P 0 m)
    (X : Finset (Fin n)) (hc : X.card = k) :
    ∃ i, indexed n k P X i ∧ ∀ t < n, ∀ d : ℕ,
      (masks n k t d).testBit i → «prefix» X t ≤ d := by
  obtain ⟨i,hi,hr⟩ := column_index X n k 0 hc (by intro x _;simp)
  refine ⟨i,⟨hi,?_⟩,?_⟩
  · intro t ht
    change row 6 (packed P i) t = _
    rw [← read_codes hm he hi,codes,hr,id_eq,zero_add,row_cut (by omega),sum_digit hn X t ht]
  · intro t ht d h
    have h1 : row 1 (masks n k t d) i = 1 := by
      simpa [row,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq] using h
    rw [masks,hr,zero_add] at h1
    simp only [«prefix»,card_filter]
    split at h1
    · assumption
    · simp at h1

end FK.Finite
