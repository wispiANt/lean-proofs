module

public import EH26.TrajectoryUltra
public import EH26.UniReal

@[expose] public section

/-! Ordered field operations on the ultrapower. -/
noncomputable section
namespace EH26.Trajectory.Ultra
open Std Lean.Grind
open scoped Classical

variable {I : Type} (U : Ultra I)

theorem hits {p} (h : U.large p) : ∃ i, p i := by
  apply Classical.byContradiction
  intro k
  exact (U.neg _).mp (U.all fun i m => k ⟨i,m⟩) h

theorem const (p : Prop) : U.large (fun _ => p) ↔ p :=
  ⟨fun h => (U.hits h).elim fun _ k => k,fun h => U.all fun _ => h⟩

theorem and_iff (p q : I → Prop) : U.large (fun i => p i ∧ q i) ↔ U.large p ∧ U.large q :=
  ⟨fun h => ⟨U.mono h (fun _ w => w.1),U.mono h (fun _ w => w.2)⟩,
    fun ⟨a,b⟩ => U.both a b⟩

theorem congr {p q : I → Prop} (h : U.large fun i => p i ↔ q i) : U.large p ↔ U.large q :=
  ⟨fun t => U.mono (U.both h t) fun _ e => e.1.mp e.2,
    fun t => U.mono (U.both h t) fun _ e => e.1.mpr e.2⟩

theorem choose {X : Type} [Nonempty X] {p : I → X → Prop}
    (h : U.large fun i => ∃ x, p i x) : ∃ a : I → X, U.large (fun i => p i (a i)) := by
  let a i := if t : ∃ x, p i x then t.choose else Classical.choice inferInstance
  exact ⟨a,U.mono h fun i t => by unfold a; rw [dite_eq_left t]; exact t.choose_spec⟩

def equivalent (F : Type) : Setoid (I → F) where
  r a b := U.large (fun i => a i = b i)
  iseqv := ⟨fun _ => U.all (fun _ => rfl),
    fun h => U.mono h (fun _ e => e.symm),
    fun h k => U.mono (U.both h k) fun _ e => e.1.trans e.2⟩

def Power (F : Type) := Quotient (U.equivalent F)
variable {U} {F : Type}

def pack (U : Ultra I) (a : I → F) : U.Power F := Quotient.mk (U.equivalent F) a

theorem pack_eq {x y : I → F} :
    U.pack x = U.pack y ↔ U.large (fun i => x i = y i) :=
  ⟨Quotient.exact,Quotient.sound (s := U.equivalent F)⟩

theorem rep (x : U.Power F) : ∃ a, x = U.pack a :=
  (Quotient.exists_rep (s := U.equivalent F) x).elim fun a e => ⟨a,e.symm⟩

def unary (f : F → F) : U.Power F → U.Power F :=
  Quotient.lift (s := U.equivalent F) (fun a => U.pack fun i => f (a i))
    (fun _ _ h => pack_eq.mpr (U.mono h fun _ e => congrArg f e))

def binary (f : F → F → F) : U.Power F → U.Power F → U.Power F :=
  Quotient.lift₂ (s₁ := U.equivalent F) (s₂ := U.equivalent F)
    (fun a b => U.pack fun i => f (a i) (b i))
    (fun _ _ _ _ h k => pack_eq.mpr (U.mono (U.both h k)
      fun _ e => _root_.congr (congrArg f e.1) e.2))

def rel (r : F → F → Prop) : U.Power F → U.Power F → Prop :=
  Quotient.lift₂ (s₁ := U.equivalent F) (s₂ := U.equivalent F)
    (fun a b => U.large fun i => r (a i) (b i))
    (fun _ _ _ _ h k => propext (U.congr (U.mono (U.both h k)
      fun _ e => Iff.of_eq (_root_.congr (congrArg r e.1) e.2))))

variable [Lean.Grind.Field F]
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast

instance : Add (U.Power F) := ⟨binary (· + ·)⟩
instance : Neg (U.Power F) := ⟨unary (- ·)⟩
instance : Sub (U.Power F) := ⟨binary (· - ·)⟩
instance : Mul (U.Power F) := ⟨binary (· * ·)⟩
instance : Div (U.Power F) := ⟨binary (· / ·)⟩
instance : Inv (U.Power F) := ⟨unary (·⁻¹)⟩
instance (n : Nat) : OfNat (U.Power F) n := ⟨U.pack fun _ => OfNat.ofNat n⟩
instance : NatCast (U.Power F) := ⟨fun n => U.pack fun _ => n⟩
instance : IntCast (U.Power F) := ⟨fun n => U.pack fun _ => n⟩
instance : SMul Nat (U.Power F) := ⟨fun n => unary (n • ·)⟩
instance : SMul Int (U.Power F) := ⟨fun n => unary (n • ·)⟩
instance : HPow (U.Power F) Nat (U.Power F) := ⟨fun x n => unary (· ^ n) x⟩
instance : HPow (U.Power F) Int (U.Power F) := ⟨fun x n => unary (· ^ n) x⟩

theorem pack_add (a b : I → F) : U.pack a + U.pack b = U.pack (fun i => a i + b i) := rfl
theorem pack_mul (a b : I → F) : U.pack a * U.pack b = U.pack (fun i => a i * b i) := rfl

instance : Lean.Grind.CommRing (U.Power F) where
  add_zero a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.add_zero _)
  add_comm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => Semiring.add_comm _ _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact pack_eq.mpr (U.all fun _ => Semiring.add_assoc _ _ _)
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact pack_eq.mpr (U.all fun _ => Semiring.mul_assoc _ _ _)
  mul_comm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => CommSemiring.mul_comm _ _)
  mul_one a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.mul_one _)
  zero_mul a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.zero_mul _)
  one_mul a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.one_mul _)
  mul_zero a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.mul_zero _)
  left_distrib a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact pack_eq.mpr (U.all fun _ => Semiring.left_distrib _ _ _)
  right_distrib a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact pack_eq.mpr (U.all fun _ => Semiring.right_distrib _ _ _)
  pow_zero a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.pow_zero _)
  pow_succ a n := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.pow_succ _ _)
  ofNat_succ n := pack_eq.mpr (U.all fun _ => Semiring.ofNat_succ _)
  ofNat_eq_natCast n := pack_eq.mpr (U.all fun _ => Semiring.ofNat_eq_natCast _)
  nsmul_eq_natCast_mul n a := by
    obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Semiring.nsmul_eq_natCast_mul _ _)
  neg_add_cancel a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Ring.neg_add_cancel _)
  sub_eq_add_neg a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => Ring.sub_eq_add_neg _ _)
  neg_zsmul i a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Ring.neg_zsmul _ _)
  zsmul_natCast_eq_nsmul n a := by
    obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Ring.zsmul_natCast_eq_nsmul _ _)
  intCast_ofNat n := pack_eq.mpr (U.all fun _ => Ring.intCast_ofNat _)
  intCast_neg i := pack_eq.mpr (U.all fun _ => Ring.intCast_neg _)

instance : Lean.Grind.Field (U.Power F) where
  toCommRing := inferInstance
  div_eq_mul_inv a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => Field.div_eq_mul_inv _ _)
  zero_ne_one h := Field.zero_ne_one (α:=F) ((U.const _).mp (pack_eq.mp h))
  inv_zero := pack_eq.mpr (U.all fun _ => Field.inv_zero)
  mul_inv_cancel {a} := by
    obtain ⟨x,rfl⟩ := rep a
    intro h
    exact pack_eq.mpr (U.mono ((U.neg _).mpr (fun t => h (pack_eq.mpr t)))
      fun _ e => Field.mul_inv_cancel e)
  zpow_zero a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Field.zpow_zero _)
  zpow_succ a n := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Field.zpow_succ _ _)
  zpow_neg a n := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => Field.zpow_neg _ _)

instance [LT F] : LT (U.Power F) := ⟨rel (· < ·)⟩
instance [LE F] : LE (U.Power F) := ⟨rel (· ≤ ·)⟩

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

omit [Lean.Grind.Field F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem pack_lt (x y : I → F) :
    U.pack x < U.pack y ↔ U.large (fun i => x i < y i) := Iff.rfl

instance : IsLinearOrder (U.Power F) where
  le_refl a := by
    obtain ⟨x,rfl⟩ := rep a
    exact U.all (fun i => show x i ≤ x i by grind)
  le_trans a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    intro s t
    exact U.mono (U.both s t) (fun i h => show x i ≤ z i by grind)
  le_antisymm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    intro s t
    exact pack_eq.mpr (U.mono (U.both s t) fun i h => by grind)
  le_total a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    by_cases h : U.large (fun i => x i ≤ y i)
    · exact .inl h
    exact .inr (U.mono ((U.neg _).mpr h) fun i t => show y i ≤ x i by grind)

instance : LawfulOrderLT (U.Power F) where
  lt_iff a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    change U.large (fun i => x i < y i) ↔ U.large (fun i => x i ≤ y i) ∧
      ¬ U.large (fun i => y i ≤ x i)
    rw [← U.neg,← U.and_iff]
    exact U.congr (U.all fun _ => LawfulOrderLT.lt_iff _ _)

instance : OrderedRing (U.Power F) where
  add_le_left_iff {a b} c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact U.congr (U.all fun _ => OrderedAdd.add_le_left_iff _)
  zero_lt_one := U.all (fun _ => OrderedRing.zero_lt_one (R:=F))
  mul_lt_mul_of_pos_left {a b c} := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    intro s t
    exact U.mono (U.both s t) fun _ h => OrderedRing.mul_lt_mul_of_pos_left h.1 h.2
  mul_lt_mul_of_pos_right {a b c} := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    intro s t
    exact U.mono (U.both s t) fun _ h => OrderedRing.mul_lt_mul_of_pos_right h.1 h.2

end EH26.Trajectory.Ultra
