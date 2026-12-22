module

public import EH26.Source50
public import EH26.ValuedProfile

/-! An ordered-field extension induces an embedding on the entire
natural value group. In particular it preserves a joint linear type even
when its entries were introduced by unrelated earlier sweeps. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Min47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

structure Hom (G H : Type) [IntModule G] [IntModule H] [LT G] [LT H] where
  apply : G → H
  zero : apply 0 = 0
  add : ∀ x y, apply (x+y) = apply x + apply y
  lt : ∀ x y, x < y ↔ apply x < apply y

namespace Hom
variable {G H : Type} [IntModule G] [IntModule H] [LT G] [LT H] (j : Hom G H)

theorem nat (n : Nat) (x : G) : j.apply (n • x) = n • j.apply x := by
  induction n with
  | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,j.zero]
  | succ n ih => rw [NatModule.add_one_nsmul,NatModule.add_one_nsmul,j.add,ih]

theorem neg (x : G) : j.apply (-x) = -j.apply x := by
  have h := j.add x (-x)
  rw [AddCommGroup.add_neg_cancel,j.zero] at h
  grind

theorem scale (n : Int) (x : G) : j.apply (n • x) = n • j.apply x := by
  cases n with
  | ofNat n =>
    change j.apply ((n:Int) • x) = (n:Int) • j.apply x
    rw [IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,j.nat]
  | negSucc n =>
    change j.apply (-((n+1:Nat):Int) • x) = -((n+1:Nat):Int) • j.apply x
    rw [IntModule.neg_zsmul,IntModule.neg_zsmul,j.neg,
      IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,j.nat]

theorem row (p : Row) (l : List G) : dot p (l.map j.apply) = j.apply (dot p l) := by
  induction p generalizing l with
  | nil => exact j.zero.symm
  | cons a p ih =>
    cases l with
    | nil => exact j.zero.symm
    | cons b l => rw [List.map_cons,dot,dot,ih,j.add,j.scale]

theorem type_eq (l : List G) : cone (l.map j.apply) = cone l := by
  funext p
  apply propext
  rw [cone,cone,j.row,j.lt (dot p l) 0,j.zero]

theorem rational [LE H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
    (d : Divisible G) (e : Divisible H) (l : List G) (p : Threshold) :
    root e (l.map j.apply) p = j.apply (root d l p) := by
  have eq : (p.1+1) • root e (l.map j.apply) p = (p.1+1) • j.apply (root d l p) := by
    rw [root_eq,← j.nat,root_eq,j.row]
  rcases LinearOrder.trichotomy (root e (l.map j.apply) p) (j.apply (root d l p)) with a|a|a
  · exact False.elim (Preorder.ne_of_lt ((scale_lt p.1).mpr a) eq)
  · exact a
  · exact False.elim (Preorder.ne_of_lt ((scale_lt p.1).mpr a) eq.symm)

end Hom

variable {F K : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [Lean.Grind.Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] (f : Map F K)

def liftVal (x : Group F) : Group K := val (f.map (onto x).choose)

theorem lift_val {x : F} (n : x ≠ 0) : liftVal f (val x) = val (f.map x) := by
  have a := (onto (val x)).choose_spec
  exact ((Basis49.mapped f).val_eq rfl rfl (Preorder.ne_of_gt a.1) n).mp a.2

def embedded : Hom (Group F) (Group K) where
  apply := liftVal f
  zero := by
    have h := lift_val f (x := 1) Lean.Grind.Field.zero_ne_one.symm
    rw [show val (1:F) = 0 from (value F).one,show f.map 1 = 1 from (Basis49.mapped f).one] at h
    exact h.trans (value K).one
  add x y := by
    obtain ⟨a,p,rfl⟩ := onto x
    obtain ⟨b,q,rfl⟩ := onto y
    have u := Preorder.ne_of_gt p
    have v := Preorder.ne_of_gt q
    rw [← pos_mul p q,lift_val f (Preorder.ne_of_gt (OrderedRing.mul_pos p q)),
      lift_val f u,lift_val f v,show f.map (a*b) = f.map a * f.map b from f.mul a b,
      Natural.mul ((Basis49.mapped_nz f).mpr u) ((Basis49.mapped_nz f).mpr v)]
  lt x y := by
    obtain ⟨a,p,rfl⟩ := onto x
    obtain ⟨b,q,rfl⟩ := onto y
    have u := Preorder.ne_of_gt p
    have v := Preorder.ne_of_gt q
    rw [lift_val f u,lift_val f v]
    exact not_congr ((Basis49.mapped f).val_le rfl rfl v u)

theorem map_value (x : F) : Valued.value (value K) (f.map x) =
    (embedded f).apply (Valued.value (value F) x) := by
  unfold Valued.value
  by_cases h : x = 0
  · rw [h,Review49.map_zero,if_pos rfl,if_pos rfl,(embedded f).zero]
  rw [if_neg h,if_neg ((Basis49.mapped_nz f).mpr h)]
  exact (lift_val f h).symm

end EH26.Frame.Cert50
