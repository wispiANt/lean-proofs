module

public import EH26.CellsExperiment

/-! Integral dyadic form of the separated exponents.
K is the fixed format bound and b the witness width. The table of
multipliers is fixed before the scale r and the prefix laws. -/

@[expose] public section
namespace EH26.Cells.Scale
open Geo.Words.Game.Marker

variable (K b r : Nat)

def weight : Nat → Nat
  | 0 => 0
  | s+1 => weight s + (2+10*(b+1)*weight s)*(K+1)

def cost (s : Nat) := r * weight K b s
def bits (s : Nat) := r + 10*(b+1)*cost K b r s
def width (s : Nat) := 2^((bits K b r s + r)*(K+1))

theorem step (s : Nat) :
    cost K b r (s+1) = cost K b r s + (bits K b r s + r)*(K+1) := by
  unfold cost bits
  rw [weight]
  unfold cost
  grind

theorem volume_eq (s : Nat) : volume (width K b r) s = 2^cost K b r s := by
  induction s with
  | zero => simp [volume,cost,weight]
  | succ s ih =>
    rw [volume,ih,width,step,Nat.pow_add,Nat.mul_comm]

theorem covers {r : Nat} (hr : 0 < r) (s : Nat) :
    2^((bits K b r s + 1)*K) ≤ width K b r s :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.add_le_add_left hr _) (Nat.le_succ _))

theorem enough {r : Nat} (hr : K ≤ r) (s : Nat) : K ≤ bits K b r s := by
  unfold bits; omega

theorem slack (s : Nat) :
    r + 2*cost K b r s*b + cost K b r s*b ≤ bits K b r s := by
  unfold bits; grind

theorem grows (s : Nat) : r ≤ cost K b r (s+1) := by
  rw [step]
  have h := Nat.mul_le_mul_left (bits K b r s + r) (show 1 ≤ K+1 by omega)
  omega

def divisor (n : Nat) := 100*(b+1)*weight K b n + 1
def scale (n L : Nat) := L.log2 / divisor K b n

theorem large (n x L : Nat) (h : 2^(x*divisor K b n) ≤ L) : x ≤ scale K b n L := by
  apply (Nat.le_div_iff_mul_le (show 0 < divisor K b n by unfold divisor; omega)).mpr
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  exact Nat.le_of_not_lt fun lt => Nat.not_le_of_lt
    ((Nat.log2_lt (Nat.ne_of_gt pos)).mp lt) h

theorem budget (n L : Nat) (h : 0 < L) :
    (volume (width K b (scale K b n L)) n)^(100*(b+1)) ≤ L := by
  rw [volume_eq,← Nat.pow_mul]
  apply Nat.le_trans _ (Nat.log2_self_le (Nat.ne_of_gt h))
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.div_mul_le_self L.log2 (divisor K b n)
  change scale K b n L * divisor K b n ≤ _ at t
  unfold divisor at t
  unfold cost
  grind

end EH26.Cells.Scale
