module

public import GeneralPosition.Widths

@[expose] public section

namespace Cascade.Binary
variable {D c m n q t : ℕ}

theorem first_size (hd : 400000 ≤ D) : ∃ m : ℕ, 0 < m ∧ 16*m^2 ≤ D ∧ D ≤ 25*m^2 := by
  have hex : ∃ m : ℕ, D < 16*(m+1)^2 := ⟨D,by nlinarith⟩
  let m := Nat.find hex
  have h : D < 16*(m+1)^2 := Nat.find_spec hex
  have hm : 4 ≤ m := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show m+1 ≤ 4 by omega) 2
    omega
  refine ⟨m,by omega,?_,?_⟩
  · by_contra! hn
    have he : D < 16*(m-1+1)^2 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have : m ≤ m-1 := Nat.find_min' hex he
    omega
  nlinarith

theorem exceptional (hw : weight q^4*c^6 ≤ D) (hd : D ≤ 256*q*c^2*n)
    (hm : D ≤ 25*m^2) :
    (8*(5*D*2^q))^2*(9*m) ≤ c*(n*m)^2 := by
  have hh : weight q^2*c^3 ≤ 5*m := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    exact le_trans (by ring_nf; exact le_rfl : (weight q^2*c^3)^2 ≤ weight q^4*c^6)
      ((hw.trans hm).trans_eq (by ring))
  have he : 14400*(256*q*2^q)^2*c^3 ≤ m := by
    unfold weight at hh
    linarith only [hh,Nat.zero_le m]
  calc
    _ ≤ (8*(5*(256*q*c^2*n)*2^q))^2*(9*m) := by gcongr
    _ = 14400*(256*q*2^q)^2*c^3 * (c*n^2*m) := by ring
    _ ≤ m*(c*n^2*m) := Nat.mul_le_mul_right _ he
    _ = _ := by ring

theorem next_size {p : ℕ} (hD : 0 < D) (hw : weight q^4*c^6 ≤ D)
    (hd : D ≤ 256*q*c^2*n) (hm : D ≤ 25*m^2) (hp : c*(n*m) ≤ 16*p^2) :
    D ≤ 25*p^2 := by
  have hh : 1024*q*c ≤ weight q^2*c^3 := by
    apply Nat.mul_le_mul
    · have hu : 1024*q ≤ weight q :=
        (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 200000)).trans
          (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^q))
      exact hu.trans (Nat.le_self_pow (by decide) _)
    exact Nat.le_self_pow (by decide) _
  have he : 16*(256*q*c)^2 ≤ D := by
    apply le_trans _ hw
    convert Nat.pow_le_pow_left hh 2 using 1 <;> ring
  have hx : 16*D ≤ (c*n)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      _ = 16*D^2 := by ring
      _ ≤ 16*(256*q*c^2*n)^2 := by gcongr
      _ = 16*(256*q*c)^2*(c*n)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hu : 4*D ≤ 5*c*n*m := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    convert Nat.mul_le_mul hx hm using 1 <;> ring
  linarith only [hu,hp,Nat.zero_le (p^2)]

end Cascade.Binary
