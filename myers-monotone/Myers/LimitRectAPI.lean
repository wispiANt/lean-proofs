module

public import Myers.LimitTransfer
public import Myers.LimitSmallBase

@[expose] public section

namespace Myers.K7.Limit

def L4 (o : Bool) (s : ℕ) : Prop :=
  ∀ z : ℝ, (kappa o s : ℝ) ≤ z → z ≤ 3 →
    delta o s (nMin o s) + 2*(beta o s : ℝ)*ellPlus o s (nMin o s) z ≤
      A0 o s (beta o s) z

def Result5 (o : Bool) (s : ℕ) (z y : ℝ) : Prop :=
  (∃ n : ℚ, y ≤ (n : ℝ) ∧ delta o s (nMin o s) + 2*(n:ℝ)*ellPlus o s (nMin o s) z ≤
    A0 o s n z) ∨
  ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ U0 o s (z+2*y) + 3*delta o s (nMin o s) ≤
    U0 o s ((1-q)*y) + A0 o s (z+q*y) y + A0 o s (q*y) (z+y)

def L5 (o : Bool) (s : ℕ) : Prop :=
  ∀ z y : ℝ, 0 ≤ z → z ≤ 3 → (beta o s : ℝ) ≤ y → (alpha o s : ℝ) ≤ y+z →
    y ≤ 3+(2+(1-o.toNat : ℝ)/nMin o s - rt s 3)^s →
    rt s z + rt s y ≤ 2+(1-o.toNat : ℝ)/nMin o s →
    Result5 o s z y

end Myers.K7.Limit
