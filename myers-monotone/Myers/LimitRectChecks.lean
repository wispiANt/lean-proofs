module

public import Myers.LimitRectCorner
public import Myers.LimitRectAPI

@[expose] public section

/-! The L4 and L5 certificate language. Every bisection includes its
midpoint in both children. All narrowing is checked against the target
region. The only external data are choices of tests and root hints. -/
namespace Myers.K7.Limit.Rect

def n (o : Bool) (s : ℕ) : ℚ := N o s (cutoff o s - s)
def margin (o : Bool) (s : ℕ) := 3 * error o s (n o s)
def boundary (o : Bool) (s : ℕ) := 2 + (1-o.toNat : ℚ)/n o s

def oneCheck (o : Bool) (s : ℕ) (L R B : ℚ) (i j k : ℕ) :=
  valid s L i && valid s R j && valid s B k &&
  decide (error o s (n o s) + 2*B*plus o s (n o s) (lo i) ≤ lowA o s B R k j)

def monoCheck (o : Bool) (s : ℕ) (L R M B q : ℚ) (a b c d e f : ℕ) :=
  valid s (R+2*B) a && valid s ((1-q)*M) b && valid s (L+q*M) c &&
    valid s B d && valid s (q*M) e && valid s (R+B) f &&
    decide (0 ≤ q ∧ q ≤ 1 ∧ high o s a + margin o s ≤ low o s b +
      lowA o s (L+q*M) B c d + lowA o s (q*M) (R+B) e f)

def chordCheck (o : Bool) (s : ℕ) (L R M B q : ℚ) (h₀ h₁ h₂ h₃ : Hints) :=
  let a := L+q*M
  let b := R+q*B
  let w := if a=b then 1 else b-a
  let c := (M+B)/2
  let d := (L+R+M+B)/2
  let e := (L+R+2*M+2*B)/2
  let ck := cornerCheck o s (margin o s) q w a b c d e
  decide (0 ≤ q ∧ q ≤ 1 ∧ 0 < w ∧ (w=b-a ∨ b=a) ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e) &&
    ck L M h₀ && ck R M h₁ && ck L B h₂ && ck R B h₃

inductive Line where
  | one (i j k : ℕ)
  | cut (a b : Line)

inductive Tree where
  | empty
  | out (i j : ℕ)
  | one (i j k : ℕ)
  | mono (q : ℚ) (a b c d e f : ℕ)
  | chord (q : ℚ) (a b c d : Hints)
  | x (a b : Tree)
  | y (a b : Tree)
  | trim (a : Tree)

def Line.check (o : Bool) (s : ℕ) : Line → ℚ → ℚ → Bool
  | .one i j k, l, r => oneCheck o s l r (beta o s) i j k
  | .cut a b, l, r => check o s a l ((l+r)/2) && check o s b ((l+r)/2) r

def Tree.check (o : Bool) (s : ℕ) : Tree → ℚ → ℚ → ℚ → ℚ → Bool
  | .empty, l, r, m, b => decide (r < l ∨ b < m)
  | .out i j, l, _, m, _ =>
    valid s l i && valid s m j && decide (boundary o s < lo i + lo j)
  | .one i j k, l, r, _, b => oneCheck o s l r b i j k
  | .mono q u v w ux uy z, l, r, m, b => monoCheck o s l r m b q u v w ux uy z
  | .chord q i j k t, l, r, m, b => chordCheck o s l r m b q i j k t
  | .x a c, l, r, m, b => check o s a l ((l+r)/2) m b && check o s c ((l+r)/2) r m b
  | .y a c, l, r, m, b => check o s a l r m ((m+b)/2) && check o s c l r ((m+b)/2) b
  | .trim a, l, r, m, b => check o s a (max l (alpha o s-b)) r (max m (alpha o s-r)) b

def capCheck (o : Bool) (s i : ℕ) (B : ℚ) :=
  valid s 3 i && decide (hi i ≤ 2 ∧ 2 ≤ boundary o s ∧ 3+(boundary o s-lo i)^s ≤ B)

def Book (o : Bool) (s : ℕ) : Prop :=
  ∃ B, (∃ i, capCheck o s i B = true) ∧
  (∃ a, Line.check o s a (kappa o s) 3 = true) ∧
  (∃ b, Tree.check o s b 0 3 (beta o s) B = true)

end Myers.K7.Limit.Rect
