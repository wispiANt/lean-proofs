module

public import EH26.Growth
public import EH26.UniComplete

/-! Binary logarithms on the project's complete ordered Cauchy field.
Define log₂ n by the supremum of a/b with 2^a ≤ n^b. Both rational
power comparisons bound this supremum on their respective sides. -/

@[expose] public section
noncomputable section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni
open R (rat)

theorem le_rat (x y : Rat) : rat x ≤ rat y ↔ x ≤ y := by
  change (¬ rat y < rat x) ↔ _
  rw [R.lt_rat,Rat.not_lt]

def Powers (n : Nat) (x : R) :=
  ∃ a b : Nat, 0 < b ∧ 2^a ≤ n^b ∧ x = rat ((a:Rat)/b)

theorem upper_power {n p q : Nat} (hq : 0 < q) (h : n^q ≤ 2^p) :
    R.Upper (Powers n) (rat ((p:Rat)/q)) := by
  rintro _ ⟨a,b,hb,le,rfl⟩
  have t : (2^a)^q ≤ (2^p)^b := Nat.le_trans (Nat.pow_le_pow_left le q) (by
    rw [← Nat.pow_mul,Nat.mul_comm b q,Nat.pow_mul]
    exact Nat.pow_le_pow_left h b)
  rw [← Nat.pow_mul,← Nat.pow_mul] at t
  have j := Geo.log_mono t
  rw [Nat.log2_two_pow,Nat.log2_two_pow] at j
  have e := Rat.natCast_le_natCast.mpr j
  rw [Rat.natCast_mul,Rat.natCast_mul] at e
  rw [le_rat]
  have u := Rat.natCast_pos.mpr hb
  have v := Rat.natCast_pos.mpr hq
  apply Rat.le_of_mul_le_mul_right _ v
  rw [Rat.div_mul_cancel (Rat.ne_of_gt v)]
  apply Rat.le_of_mul_le_mul_right _ u
  rw [Rat.mul_comm _ (q:Rat),Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt u)]
  grind

theorem exists_log (n : Nat) (hn : 0 < n) :
    ∃ x, R.Upper (Powers n) x ∧ ∀ y, R.Upper (Powers n) y → x ≤ y := by
  apply R.complete
  · exact ⟨_,n.log2,1,by decide,by rw [Nat.pow_one]; exact (Tail.log_interval hn).1,rfl⟩
  · exact ⟨_,upper_power (q:=1) (by decide)
      (show n^1 ≤ 2^(n.log2+1) by rw [Nat.pow_one]; exact Nat.le_of_lt Nat.lt_log2_self)⟩

def binary (n : Nat) := if h : 0 < n then (exists_log n h).choose else (0:R)

theorem lower_binary {n p q : Nat} (hn : 0 < n) (hq : 0 < q) (h : 2^p ≤ n^q) :
    rat ((p:Rat)/q) ≤ binary n := by
  rw [binary,dif_pos hn]
  exact (exists_log n hn).choose_spec.1 _ ⟨p,q,hq,h,rfl⟩

theorem upper_binary {n p q : Nat} (hn : 0 < n) (hq : 0 < q) (h : n^q ≤ 2^p) :
    binary n ≤ rat ((p:Rat)/q) := by
  rw [binary,dif_pos hn]
  exact (exists_log n hn).choose_spec.2 _ (upper_power hq h)

private theorem one (x : Rat) : x/1 = x := by
  have := Rat.div_mul_cancel (a:=x) (b:=1) (by decide)
  grind

theorem binary_bounds (n : Nat) :
    rat n.log2 ≤ binary n ∧ binary n ≤ rat ((n.log2:Rat)+1) := by
  by_cases hn : 0 < n
  · obtain ⟨l,u⟩ := Tail.log_interval hn
    have p := lower_binary hn (q:=1) (by decide)
      (show 2^n.log2 ≤ n^1 by rw [Nat.pow_one]; exact l)
    have b := upper_binary hn (q:=1) (by decide)
      (show n^1 ≤ 2^(n.log2+1) by rw [Nat.pow_one]; exact Nat.le_of_lt u)
    simp only [Rat.natCast_add,Rat.natCast_ofNat,one] at p b
    exact ⟨p,b⟩
  have e : n = 0 := by omega
  rw [binary,dif_neg hn,e,show Nat.log2 0 = 0 by decide]
  change rat 0 ≤ rat 0 ∧ rat 0 ≤ rat (0+1)
  rw [le_rat,le_rat]
  decide +kernel

end EH26.Joint
