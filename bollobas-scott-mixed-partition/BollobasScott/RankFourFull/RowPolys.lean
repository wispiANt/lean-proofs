module

public import BollobasScott.RankFourFull.CertEval

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def F₀ := X - (frac 23 100 + frac 98 100 * X)*X^3*(K 1-X)
def num (b : Bool) := if b then U+R else F₀
def den (b : Bool) := if b then K 1+U else K 1
def left := F₀*(K 1+U)-(U+R)
def blue (b : Bool) := den b*D - B*(den b+num b)
def Q (h : ℕ) (S : ℤ) := frac 1 2 * (K S^2 - K h)
def Z (j k : ℕ) := frac 1 53 * (K 72 * K j - K 125) + K k
def T (h j k : ℕ) (S : ℤ) :=
  if h = 0 then K 0 else
    if h = 2 ∧ j = 2 ∧ k = 1 then (if S = 0 then frac 16 5 else K 6)
    else K h-K 1+K h*Z j k
def multi (h j k : ℕ) (S : ℤ) (b : Bool) :=
  let g := den b
  let f := num b
  let q := Q h S
  let l := (K 1-R)^(j-k)*(g-f)^k
  let r := (K 1+R)^(j-k)*(g+f)^k
  K 2 * (Pr+D*(q - Z j k*K S*U - T h j k S*U^2))*g^k -
    (W*((K 1+q+K S)*l) + B*((K 1+q-K S)*r))

def adjust (h : ℕ) (S : ℤ) :=
  (if h = 2 then frac 26 100 else K 0)*(Q h S-U^2) -
    (if h = 2 then frac 186 100 else if h = 1 then frac 27 10 else K 0)*
      (K S*U + K h*U^2)
def save₁ := frac 295 1000 * D
def save₂ := frac 313 1000 * D - frac 2 5*(Pr - D*(K 1+frac 16 5*U^2))
def save₃ := frac 16 25 * D + K 8*(frac 25 8*U^2*D-(Pr-D))
def witness (h j : ℕ) (S : ℤ) (credit : P) (b : Bool) :=
  (Pr+D*adjust h S-credit)*den b^(j-2) -
    K 2 * R * B * (den b+num b)^(j-2) * (K 1+Q h S-K S)

def run (f : Bool → P) : Bool :=
  test 0 64 (f false) && test 63 128 (f true)

def splitRun (f : Bool → P) : Bool :=
  test 0 32 (f false) && test 32 64 (f false) &&
  test 63 95 (f true) && test 95 128 (f true)

theorem left_ok : test 0 63 left = true := by decide +kernel
theorem right_ok : test 64 128 (-left) = true := by decide +kernel
theorem blue_ok : run blue = true := by decide +kernel

def pass (f : Bool → P) : Bool := run f || splitRun f
def allSavings (h j : ℕ) (S : ℤ) :=
  pass (witness h j S save₁) && pass (witness h j S save₂) &&
    pass (witness h j S save₃)

end
end BollobasScott.RankFour.Full.Cert
