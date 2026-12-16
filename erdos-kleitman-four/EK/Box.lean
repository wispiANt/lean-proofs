module

public import EK.FiniteData

@[expose] public section


/-! Packed verification of the finite square test.
The three variables have strides 1, 5 and 25. Each digit occupies 1024 bits.
The absolute coefficient sum is bounded throughout, independently of the digits. -/
namespace EK.Finite.Box

structure Packed where
  val : Int
  mass : Nat
  den : Nat

def add (p q : Packed) : Packed :=
  let d := Nat.gcd p.den q.den
  let a := q.den / d
  let b := p.den / d
  ⟨p.val*a + q.val*b, p.mass*a + q.mass*b, p.den*a⟩

/-- Split the second factor into bounded blocks so that even the largest
certificate does not require one very wide multiplication. -/
def blocks (a : Nat) : Nat → Nat → Nat
  | 0, b => a*b
  | n+1, b =>
    if b < 2^16384 then a*b else
    a*(b &&& (2^16384-1)) + (blocks a n (b >>> 16384) <<< 16384)

set_option exponentiation.threshold 16384 in
theorem blocks_eq (a n b : Nat) : blocks a n b = a*b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [blocks]
    split
    · rfl
    rw [ih, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div']

def product (a b : Int) : Int :=
  let x := a.natAbs
  let y := b.natAbs
  let z := if x < y then blocks y 210 x else blocks x 210 y
  (z : Int) * (a.sign * b.sign)

theorem product_eq (a b : Int) : product a b = a*b := by
  have e : (if a.natAbs < b.natAbs then blocks b.natAbs 210 a.natAbs
      else blocks a.natAbs 210 b.natAbs) = a.natAbs*b.natAbs := by
    simp only [blocks_eq]
    split
    · exact Nat.mul_comm _ _
    · rfl
  unfold product
  dsimp only
  rw [Int.mul_comm, e, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm b.sign, ← Int.mul_assoc, Int.sign_mul_natAbs, Int.sign_mul_natAbs]

def mul (p q : Packed) : Packed := ⟨product p.val q.val, p.mass*q.mass, p.den*q.den⟩
def sc (c : Rat) (p : Packed) : Packed :=
  ⟨product c.num p.val, c.num.natAbs*p.mass, c.den*p.den⟩
def bit (i : Nat) : Packed := ⟨(2:Int)^(1024*i), 1, 1⟩
instance : Add Packed := ⟨add⟩
instance : Mul Packed := ⟨mul⟩

def rep : Nat := (2^(1024*125)-1)/(2^1024-1)
def passes (p : Packed) : Bool :=
  decide (0 < p.den ∧ p.mass < 2^1022 ∧ (rep : Int) ≤ p.val ∧
    ((p.val.toNat - rep) &&& (rep * 2^1023)) = 0)

def square (K : Nat) (yl yh G : Rat) (v : Row) : Bool :=
  let k : Rat := K
  let N := n k
  let d := (k-1)/(3*k)
  let u := d*(k-2)/(3*k-1)
  let kap := k*(N-k)/(N*(N-1))
  let kap1 := (k+1)*(N-k-1)/(N*(N-1))
  let (h3,h4,h22) := moment N k
  let (s3,s4,s22) := moment N (k+1)
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let cubic := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3+
    2*(G-1/(N*G))*quartic
  let j := 1/(N*G)
  let D0 := v.J^2/(2*v.B)-d
  let H := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  let variance := 2*k/(9*k-3)
  let o := bit 0
  let X := bit 1
  let Y := bit 5
  let Z := bit 25
  let base := (o+X)*(o+Y)
  let P := base*(o+Z)
  let b0 := sc v.lo o + sc v.hi X
  let b := b0*(o+Y)*(o+Z)
  let t0 := b0*(sc yl o + sc yh Y)
  let t := t0*(o+Z)
  let a := (sc (A k) base + sc (s₀ K) (b0*(o+Y)) + sc (s₁ K - s₀ K) t0)*o +
    (sc (1/2) base + t0)*Z
  let c := P + sc (-E k) a
  let V := a*(P+sc (-1) a)
  let P2 := P*P
  let P4 := P2*P2
  let main := c*c + sc (2*v.W) (c*P) + sc (v.W^2+2*gamma k*h*v.F^2-quartic/N) P2 +
    sc (D0^2+H^2-2*D0*v.W) (a*P) + sc (2*gamma k*(A2*v.tau^2+L)) (t*P)
  let wcoef := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wlin := (sc wcoef P + sc (2*v.B) c + sc (2*v.B*d) a +
    sc (2*gamma k*A2*variance/kap) b)*P
  let wquad := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  [sc (-3*gamma k/5) t, sc (E k/6) P + sc (1-2*E k/3) a + sc (-2*E k/3) t].all fun m =>
    let cov := m*P + sc (-1) (a*c)
    let part := (main + sc (-2*v.C) (m*P) + sc (u-d) cov + sc (u*d) V)*P2
    [u,-d].all fun y =>
      let w := sc (1/(1-y)) cov + sc (-y/(1-y)) V
      let val := part + sc ((1-u)*(1+d)) (w*P2) + w*wlin + sc wquad (w*w)
      [0,(1/4 : Rat)].all fun x =>
        let z := G-13/5*x
        let const := z*N*j^2+4*x*(3*k/N+j)^2
        passes (sc (-1) val + sc (-cubic*const) P4 + sc (-cubic*(z-2*j)/kap) (w*P2))

def test (k : Nat) (y : Rat) : Bool :=
  (rows k y).all (square k y (if k = 4 ∧ y = 0 then 4/5 else 1) (g k y))

end EK.Finite.Box
