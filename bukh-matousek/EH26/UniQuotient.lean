module

public import EH26.UniSequences

@[expose] public section

/-! Reals as equivalence classes of rational Cauchy sequences. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

def R := Quotient Seq.equiv

namespace R

def ofSeq (a : Seq) : R := Quotient.mk Seq.equiv a
def rat (x : Rat) : R := ofSeq (Seq.const x)
theorem rep (x : R) : ∃ a, x = ofSeq a := by
  obtain ⟨a,h⟩ := Quotient.exists_rep (s:=Seq.equiv) x; exact ⟨a,h.symm⟩
theorem same {a b : Seq} (h : ∀ n, a n = b n) : ofSeq a = ofSeq b :=
  Quotient.sound (Seq.same_of_event ⟨0,fun n _ => h n⟩)

instance : Add R := ⟨Quotient.lift₂ (fun a b => ofSeq (a.add b))
  (fun _ _ _ _ h k => Quotient.sound (Seq.add_congr h k))⟩
instance : Mul R := ⟨Quotient.lift₂ (fun a b => ofSeq (a.mul b))
  (fun _ _ _ _ h k => Quotient.sound (Seq.mul_congr h k))⟩
instance : Neg R := ⟨Quotient.lift (fun a => ofSeq a.neg)
  (fun _ _ h => Quotient.sound (Seq.neg_congr h))⟩
instance : Sub R := ⟨fun x y => x + -y⟩
instance : LT R := ⟨Quotient.lift₂ Seq.Less (fun _ _ _ _ h k => propext (Seq.less_congr h k))⟩
instance : LE R := ⟨fun x y => ¬y < x⟩

theorem lt_seq (a b : Seq) : ofSeq a < ofSeq b ↔ Pos (fun n => b n - a n) := Iff.rfl
theorem lt_rat (a b : Rat) : rat a < rat b ↔ a < b := by
  change Pos (fun _ => b-a) ↔ _
  rw [pos_const]; grind
theorem lt_irrefl (x : R) : ¬ x < x := by obtain ⟨a,rfl⟩ := rep x; exact Seq.irrefl _
theorem lt_trans {x y z : R} : x < y → y < z → x < z := by
  obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; obtain ⟨c,rfl⟩ := rep z
  exact Seq.trans
instance : Std.IsLinearOrder R where
  le_refl := lt_irrefl
  le_trans x y z := by
    obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y; obtain ⟨c,rfl⟩ := rep z
    exact fun h k t => (Seq.cotrans (a:=c) (c:=a) t b).elim k h
  le_antisymm x y := by
    obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y
    exact fun h k => Quotient.sound (s:=Seq.equiv) (show Seq.Same a b from ⟨k,h⟩)
  le_total x y := by
    by_cases h : x < y
    · exact .inl (fun t => lt_irrefl x (lt_trans h t))
    · exact .inr h
instance : Std.LawfulOrderLT R where
  lt_iff x y := by
    change x < y ↔ (¬y < x) ∧ ¬¬x < y
    exact ⟨fun t => ⟨fun h => lt_irrefl _ (lt_trans t h),fun f => f t⟩,fun h => Classical.byContradiction h.2⟩

instance : NatCast R := ⟨fun n => rat n⟩
instance : IntCast R := ⟨fun n => rat n⟩
instance (n : Nat) : OfNat R n := ⟨rat (n:Rat)⟩
instance : SMul Nat R := ⟨fun n a => rat n * a⟩
instance : SMul Int R := ⟨fun n a => rat n * a⟩
instance : HPow R Nat R := ⟨fun a n => Nat.rec 1 (fun _ b => b * a) n⟩

theorem add_seq (a b : Seq) : ofSeq a + ofSeq b = ofSeq (a.add b) := rfl
theorem mul_seq (a b : Seq) : ofSeq a * ofSeq b = ofSeq (a.mul b) := rfl
theorem neg_seq (a : Seq) : -ofSeq a = ofSeq a.neg := rfl
theorem add_rat (a b : Rat) : rat a + rat b = rat (a+b) := same (fun _ => rfl)
theorem mul_rat (a b : Rat) : rat a * rat b = rat (a*b) := same (fun _ => rfl)
theorem neg_rat (a : Rat) : -rat a = rat (-a) := same (fun _ => rfl)
theorem sub_rat (a b : Rat) : rat a - rat b = rat (a-b) := by
  change rat a + -rat b = _
  rw [neg_rat,add_rat,Rat.sub_eq_add_neg]

instance : Lean.Grind.CommRing R where
  add_zero a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; exact Rat.add_zero _
  add_comm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    apply same; intro n; exact Rat.add_comm _ _
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    apply same; intro n; exact Rat.add_assoc _ _ _
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    apply same; intro n; exact Rat.mul_assoc _ _ _
  mul_comm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    apply same; intro n; exact Rat.mul_comm _ _
  mul_one a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; exact Rat.mul_one _
  zero_mul a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; exact Rat.zero_mul _
  one_mul a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; exact Rat.one_mul _
  right_distrib a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    apply same; intro n; exact Rat.add_mul _ _ _
  mul_zero a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; exact Rat.mul_zero _
  left_distrib a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    apply same; intro n; exact Rat.mul_add _ _ _
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change rat ((n+1:Nat):Rat) = rat n + rat 1
    rw [add_rat]; simp
  neg_add_cancel a := by
    obtain ⟨x,rfl⟩ := rep a; apply same; intro n; change -(x n) + x n = 0; grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    obtain ⟨x,rfl⟩ := rep a
    apply same; intro n; change ((-i:Int):Rat) * x n = -((i:Rat)*x n)
    simp; grind
  zsmul_natCast_eq_nsmul n a := by
    change rat ((n:Int):Rat)*a = rat n*a; rfl
  intCast_ofNat n := by
    change rat ((n:Int):Rat) = rat n; rfl
  intCast_neg i := by
    change rat ((-i:Int):Rat) = -rat i; rw [neg_rat]; simp

end R
end EH26.Sweep.Scalar.Field.Uni
