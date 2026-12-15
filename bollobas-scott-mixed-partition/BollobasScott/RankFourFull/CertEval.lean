module

public import BollobasScott.RankFourFull.Polynomial

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure P where
  nums : Coeff
  den : ℕ
  pd : 0 < den

def E (x : ℝ) (p : P) := val x p.nums / p.den
def K (a : ℤ) : P := ⟨[a],1,by decide⟩
def frac (a : ℤ) (b : ℕ) (hb : 0 < b := by decide) : P := ⟨[a],b,hb⟩
def X : P := ⟨[0,1],1,by decide⟩
def powP (p : P) : ℕ → P
  | 0 => K 1
  | n+1 =>
    let q := powP p n
    ⟨times q.nums p.nums,q.den*p.den,Nat.mul_pos q.pd p.pd⟩

instance : Pow P ℕ := ⟨powP⟩
instance : Add P := ⟨fun p q =>
  ⟨plus (scale q.den p.nums) (scale p.den q.nums),p.den*q.den,Nat.mul_pos p.pd q.pd⟩⟩
instance : Neg P := ⟨fun p => ⟨scale (-1) p.nums,p.den,p.pd⟩⟩
instance : Sub P := ⟨fun p q => p + -q⟩
instance : Mul P := ⟨fun p q => ⟨times p.nums q.nums,p.den*q.den,Nat.mul_pos p.pd q.pd⟩⟩

variable (p q : P) (x : ℝ)
@[simp] lemma EK (a : ℤ) : E x (K a) = a := by simp [E,K,val]
@[simp] lemma EF (a : ℤ) (b : ℕ) (hb) : E x (frac a b hb) = a/(b:ℝ) := by simp [E,frac,val]
@[simp] lemma EX : E x X = x := by simp [E,X,val]
@[simp] lemma EA : E x (p+q) = E x p + E x q := by
  change val x (plus _ _) / ((p.den*q.den : ℕ):ℝ) = _
  rw [val_plus,val_scale,val_scale]
  have := p.pd
  have := q.pd
  simp only [E,Int.cast_natCast,Nat.cast_mul]
  field_simp
@[simp] lemma EN : E x (-p) = -E x p := by
  change val x (scale (-1) p.nums) / p.den = _
  simp [val_scale,E,neg_div]
@[simp] lemma ES : E x (p-q) = E x p - E x q := by
  change E x (p + -q) = _
  rw [EA,EN,sub_eq_add_neg]
@[simp] lemma EM : E x (p*q) = E x p * E x q := by
  change val x (times p.nums q.nums) / ((p.den*q.den : ℕ):ℝ) = _
  simp only [val_times,Nat.cast_mul,E,div_mul_div_comm]
@[simp] lemma EP (n : ℕ) : E x (p^n) = E x p ^n := by
  induction n with
  | zero => change E x (K 1) = _; simp
  | succ n ih =>
    change E x (p^n*p) = _
    rw [EM,ih,pow_succ]

def test (a b : ℤ) (p : P) := positive (hom a b p.nums).1
theorem nonneg {a b : ℤ} {x : ℝ} {p : P}
    (lo : (a:ℝ) ≤ 128*x) (hi : 128*x < b) (h : test a b p = true) : 0 ≤ E x p :=
  div_nonneg (sound lo hi h) (by positivity)

def U := frac 53 125 * X + frac 1 20 * X^3
def R := X - U * (K 1-X^2)
def D := K 1 - R^2
def Pr := K 1 + U*R
def W := (K 1+U)*(K 1+R)
def B := (K 1-U)*(K 1-R)
def lowPoly := Pr-D*(K 1+frac 16 5*U^2)

theorem low_test : test 0 128 lowPoly = true := by decide +kernel

end
end BollobasScott.RankFour.Full.Cert
