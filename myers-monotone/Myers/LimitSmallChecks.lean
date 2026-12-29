module

public import Myers.LimitSmallBase
public import Myers.LimitRectNum

@[expose] public section

/-! Exact L1 and L2 tests. The three rational
witnesses per row are lower bounds for roots, checked by raising to s. -/
namespace Myers.K7.Limit.Small

def witness (o : Bool) (s j : ℕ) : ℚ :=
  (if s=2 then ((if o then [18257,7071,59581] else [31622,18257,91287]) : List ℕ)[j]!
    else ([40548,32182,72642,50813,42728,78685,58181,50649,82549,
      63677,56730,85230,67918,61515,87198,71283,65367,88704,
      74015,68529,89894,76276,71168,90856,78177,73403,91652,
      79798,75319,92320,81195,76979,92889,82412,78431,93380,
      83482,79712,93807,84429,80849,94183,85274,81867,94515,
      86032,82782,94812,86716,83609,95078,87336,84361,95318,
      87901,85047,95536,88418,85675,95735,88892,86253,95916,
      89329,86786,96083,89733,87280,96237,90108,87737,96379,
      90456,88164,96511,90781,88561,96633] : List ℕ)[3*(s-3)+j]!) / (100000 : ℚ)

def n (o : Bool) (s : ℕ) := N o s (cutoff o s - s)
def p (o : Bool) (s : ℕ) := n o s * witness o s 0 - s - 1
def upper (o : Bool) (s : ℕ) := alpha o s * (1 + 2*s/p o s)
def lower (o : Bool) (s j : ℕ) := Rect.lowerU o s (witness o s j) - Rect.error o s (n o s)
def grad (o : Bool) (s j : ℕ) := Rect.plus o s (n o s) (witness o s j)

def valid (o : Bool) (s : ℕ) : Prop :=
  0 ≤ witness o s 0 ∧ witness o s 0 ≤ 2 ∧ witness o s 0 ^ s ≤ alpha o s ∧
  0 ≤ witness o s 1 ∧ witness o s 1 ≤ 2 ∧ witness o s 1 ^ s ≤ beta o s ∧
  0 ≤ witness o s 2 ∧ witness o s 2 ≤ 2 ∧ witness o s 2 ^ s ≤ kappa o s + beta o s ∧
  0 < p o s ∧ upper o s ≤ 1/8 ∧
  2 * bar o s * upper o s ^ 2 ≤ lower o s 0 - alpha o s * grad o s 0 ∧
  beta o s * (grad o s 0 + 2 * bar o s * alpha o s) ≤ lower o s 1 ∧
  beta o s * (grad o s 2 + 2 * bar o s * (kappa o s + beta o s)) ≤ lower o s 1

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem verify (o : Bool) (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28) : valid o s := by
  cases o <;> interval_cases s <;> unfold valid <;> decide +kernel
end Myers.K7.Limit.Small
