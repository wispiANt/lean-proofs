module

public import RainbowP5.Tables

@[expose] public section
namespace RainbowP5
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def bit (x i : Nat) := (x >>> i) &&& 1
def slot (x i : Nat) := (x >>> (24*i)) &&& 16777215
def image (p i : Nat) := (p >>> (6*i)) &&& 63

def pair (a b c d : Nat) : Nat :=
  let w := slot (tabD a) b
  20000000000000 + 264935*w - 1000000*w*bit adj (64*c+d)

def triple (a b c d : Nat) : Nat :=
  let v := slot (tabP a) (64*b+c)
  let w := slot (tabQ a) (64*b+c)
  40000000000000 + 514718*v + 1000000*w*bit core d -
    (1000000*v*bit pal d + 948530*w)

def score (a b c d : Nat) : Nat :=
  pair a b c d + pair a c b d + pair a d b c +
  pair b c a d + pair b d a c + pair c d a b +
  triple a b c d + triple a b d c + triple a c d b + triple b c d a

def permScore (p a b c d : Nat) : Nat :=
  score (image p a) (image p b) (image p c) (image p d)

def total (a b c d : Nat) : Nat :=
  permScore swap0 a b c d + permScore swap1 a b c d +
  permScore swap2 a b c d + permScore swap3 a b c d

theorem tight : total 0 4 5 38 = 1120000000000544 := by decide +kernel
end RainbowP5
