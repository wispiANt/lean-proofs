module

public import GeneralPosition.LayerSize

@[expose] public section

namespace Cascade.Binary

/-- The denominator in the lower bound on the number of releases per row,
indexed by the number of levels still to build. -/
def loss (j : ℕ) := 512*2^j*4^(2^j)

variable {D q t c m n p j : ℕ}

theorem loss_step (j : ℕ) : loss j ^ 2 = 16*2^(j+1+3)*loss (j+1) := by
  unfold loss
  rw [pow_add (2:ℕ) (j+1),pow_succ (2:ℕ) j,pow_mul]
  ring

theorem start_loss (hq : 8 ≤ q) (hu : D ≤ 2^(2^q)) (ht : c*t ≤ D) (hm : 0 < m) :
    c*t ≤ loss (q-1)*m := by
  have he : (2:ℕ)^(2^q) = 4^(2^(q-1)) := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,mul_comm 2,← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he] at hu
  exact ((ht.trans hu).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 512*2^(q-1)))).trans
    (Nat.le_mul_of_pos_right _ hm)

theorem advance (hl : c*t ≤ loss (j+1)*m) (hw : t ≤ 2^(j+1+3)*n)
    (hp : c*(n*m) ≤ 16*p^2) : c*t ≤ loss j*p := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow (loss j),loss_step,sq (c*t)]
  calc
    _ ≤ c*(2^(j+1+3)*n)*(loss (j+1)*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hl
    _ = 2^(j+1+3)*loss (j+1)*(c*(n*m)) := by ring
    _ ≤ 2^(j+1+3)*loss (j+1)*(16*p^2) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

end Cascade.Binary
