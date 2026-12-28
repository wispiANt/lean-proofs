module

public import JoinScan

@[expose] public section

/-! The high bit of each 201-bit digit certifies one comparison.
A local bound excludes carries between neighboring terminal indices. -/
namespace AllColours.Bounded.Grid.Pack
def bias : ℕ := 2^200
def base : ℕ := 2^201

def test (x y m : ℕ) : Bool := decide ((y + m - x) &&& m = m)

lemma peel {a b x y m : ℕ} (ha : a < bias) (hb : b < bias)
    (ok : test (base*x+a) (base*y+b) (base*m+bias)) :
    a ≤ b ∧ test x y m := by
  simp only [test,decide_eq_true_eq] at ok ⊢
  have he : base = 2*bias := by decide
  have hp : 0 < bias := by decide
  have h : x ≤ y+m := by
    by_contra! h
    have hu := Nat.mul_le_mul_left base (show y+m+1 ≤ x from h)
    rw [Nat.mul_add,Nat.mul_add,mul_one] at hu
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_and] at ok
    omega
  let d := b + bias - a
  have hd : d < base := by unfold d; omega
  have hw : base*y+b+(base*m+bias)-(base*x+a) = base*(y+m-x)+d := by
    rw [Nat.mul_sub,Nat.mul_add]
    have := Nat.mul_le_mul_left base h
    rw [Nat.mul_add] at this
    unfold d
    omega
  rw [hw] at ok
  constructor
  · have e := congrArg (fun n : ℕ => n.testBit 200) ok
    change ((base*(y+m-x)+d) &&& (base*m+bias)).testBit 200 = _ at e
    rw [Nat.testBit_and,show (base*m+bias).testBit 200 = true by
      erw [Nat.testBit_two_pow_mul_add _ (show bias < 2^201 by decide),ite_eq_left (by decide)]
      exact Nat.testBit_two_pow_self] at e
    erw [Bool.and_true,Nat.testBit_two_pow_mul_add _ hd,ite_eq_left (by decide)] at e
    by_contra! h'
    rw [Nat.testBit_lt_two_pow (show d < 2^200 by change d < bias; unfold d; omega)] at e
    contradiction
  · have e := congrArg (fun n : ℕ => n >>> 201) ok
    rw [Nat.shiftRight_and_distrib] at e
    have shift (n c : ℕ) (hc : c < base) : (base*n+c) >>> 201 = n := by
      rw [Nat.shiftRight_eq_div_pow,add_comm]
      change (c+base*n)/base = n
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hc,zero_add]
    rwa [shift _ _ hd,shift _ _ (by decide)] at e

end AllColours.Bounded.Grid.Pack
