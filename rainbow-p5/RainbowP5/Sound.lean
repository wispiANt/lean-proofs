module

public import RainbowP5.Replay

@[expose] public section
namespace RainbowP5
set_option maxHeartbeats 2000000

def signedPair (a b c d : Nat) : Int :=
  let w := slot (tabD a) b
  (↑(264935*w) : Int) - ↑(1000000*w*bit adj (64*c+d))

def signedTriple (a b c d : Nat) : Int :=
  let v := slot (tabP a) (64*b+c)
  let w := slot (tabQ a) (64*b+c)
  (↑(514718*v + 1000000*w*bit core d) : Int) -
    ↑(1000000*v*bit pal d + 948530*w)

theorem guard (x y i j : Nat) :
    1000000 * slot x i * bit y j ≤ 16777215000000 :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 (show slot x i ≤ 16777215 from
    Nat.and_le_right)) (show bit y j ≤ 1 from Nat.and_le_right)

theorem pair_ok (a b c d : Nat) :
    (pair a b c d : Int) = signedPair a b c d + 20000000000000 := by
  have := guard (tabD a) adj b (64*c+d)
  unfold pair signedPair
  dsimp only
  omega

theorem triple_ok (a b c d : Nat) :
    (triple a b c d : Int) = signedTriple a b c d + 40000000000000 := by
  have := guard (tabP a) pal (64*b+c) d
  have hw : slot (tabQ a) (64*b+c) ≤ 16777215 := Nat.and_le_right
  unfold triple signedTriple
  dsimp only
  omega

def signedScore (a b c d : Nat) : Int :=
  signedPair a b c d + signedPair a c b d + signedPair a d b c +
  signedPair b c a d + signedPair b d a c + signedPair c d a b +
  signedTriple a b c d + signedTriple a b d c + signedTriple a c d b + signedTriple b c d a

theorem score_ok (a b c d : Nat) :
    (score a b c d : Int) = signedScore a b c d + 280000000000000 := by
  simp only [score, signedScore, Int.natCast_add, pair_ok, triple_ok]
  omega

def contribution (p a b c d : Nat) : Int :=
  signedScore (image p a) (image p b) (image p c) (image p d)

def coeff (a b c d : Nat) : Int :=
  contribution swap0 a b c d + contribution swap1 a b c d +
  contribution swap2 a b c d + contribution swap3 a b c d

theorem total_ok (a b c d : Nat) :
    (total a b c d : Int) = coeff a b c d + 1120000000000000 := by
  simp only [total, coeff, contribution, permScore, Int.natCast_add, score_ok]
  omega

theorem tight_signed : coeff 0 4 5 38 = 544 := by
  have := total_ok 0 4 5 38
  rw [tight] at this
  omega

end RainbowP5
