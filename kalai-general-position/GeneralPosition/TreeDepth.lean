module

public import GeneralPosition.Incidence

@[expose] public section

namespace Cascade.Binary

def weight (q : ℕ) := 200000*q*2^q

theorem weight_bound {q : ℕ} (hq : 9 ≤ q) :
    weight q^16 ≤ 2^(2^(q-1))*10^108 := by
  induction q, hq using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have he : weight (j+1) ≤ 4*weight j := by
      unfold weight
      rw [pow_succ]
      linarith only [Nat.mul_le_mul_right (2^j) hj,Nat.zero_le (2^j)]
    have hb : 4^16 ≤ (2:ℕ)^(2^(j-1)) := by
      apply le_trans (by decide : 4^16 ≤ (2:ℕ)^(2^8))
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have hh := Nat.pow_le_pow_left he 16
    rw [mul_pow] at hh
    apply hh.trans
    apply (Nat.mul_le_mul hb ih).trans
    rw [← mul_assoc,← pow_add,Nat.add_sub_cancel]
    have hz : (2:ℕ)^(j-1)+2^(j-1) = 2^j := by
      rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [hz]

theorem tree_depth {D c : ℕ} (hc : 7 ≤ c) (hd : 10^36*c^8 ≤ D) :
    ∃ q : ℕ, 8 ≤ q ∧ D ≤ 2^(2^q) ∧ weight q^4*c^6 ≤ D := by
  have hex : ∃ q : ℕ, 8 ≤ q ∧ D ≤ 2^(2^q) := by
    refine ⟨D+8,by omega,?_⟩
    exact (Nat.le_add_right D _).trans ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  let q := Nat.find hex
  obtain ⟨hq,hu⟩ := Nat.find_spec hex
  change 8 ≤ q at hq
  have hh : weight q^16 ≤ D*10^108 := by
    rcases hq.eq_or_lt with he|he
    · rw [← he]
      have hm : 10^36 ≤ D :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < c^8)).trans hd
      exact le_trans (by decide +kernel : weight 8^16 ≤ 10^36*10^108)
        (Nat.mul_le_mul_right _ hm)
    have hprev : 2^(2^(q-1)) ≤ D := by
      by_contra! h
      have hle : q ≤ q-1 := Nat.find_min' hex ⟨by omega,h.le⟩
      omega
    exact (weight_bound he).trans (Nat.mul_le_mul_right _ hprev)
  refine ⟨q,hq,hu,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  calc
    _ = weight q^16*c^24 := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ D*10^108*c^24 := Nat.mul_le_mul_right _ hh
    _ = D*(10^36*c^8)^3 := by rw [mul_pow,← pow_mul,← pow_mul,mul_assoc]
    _ ≤ D*D^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)
    _ = _ := by ring

end Cascade.Binary
