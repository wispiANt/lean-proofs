module

public import EH26.FrameAlmost
public import EH26.TrajectoryPower

@[expose] public section

/-! An ordered additive ultrapower, kept separate from the field
instances on the underlying quotient. -/
namespace EH26.Frame.Linear
open Lean.Grind Std Trajectory

def Extension {I : Type} (U : Ultra I) (G : Type) := U.Power G

namespace Extension
variable {I G : Type} (U : Ultra I)

def pack (x : I → G) : Extension U G := U.pack x
variable {U}

theorem rep (x : Extension U G) : ∃ a : I → G, x = pack U a := Ultra.rep x

theorem eq {a b : I → G} : pack U a = pack U b ↔ U.large (fun i => a i = b i) :=
  Ultra.pack_eq

instance [LE G] : LE (Extension U G) := ⟨Ultra.rel (· ≤ ·)⟩
instance [LT G] : LT (Extension U G) := ⟨Ultra.rel (· < ·)⟩
instance [IntModule G] : Zero (Extension U G) := ⟨pack U (fun _ => 0)⟩
instance [IntModule G] : Add (Extension U G) := ⟨Ultra.binary (· + ·)⟩
instance [IntModule G] : Neg (Extension U G) := ⟨Ultra.unary (- ·)⟩
instance [IntModule G] : Sub (Extension U G) := ⟨Ultra.binary (· - ·)⟩
instance [IntModule G] : SMul Nat (Extension U G) := ⟨fun n => Ultra.unary (n • ·)⟩
instance [IntModule G] : SMul Int (Extension U G) := ⟨fun n => Ultra.unary (n • ·)⟩

variable [IntModule G]

instance : IntModule (Extension U G) where
  add_zero a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => AddCommMonoid.add_zero _)
  add_comm a b := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    exact eq.mpr (U.all fun _ => AddCommMonoid.add_comm _ _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    obtain ⟨z,rfl⟩ := rep c
    exact eq.mpr (U.all fun _ => AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg a b := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    exact eq.mpr (U.all fun _ => AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => IntModule.zero_zsmul _)
  one_zsmul a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => IntModule.one_zsmul _)
  add_zsmul m n a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul n a := by
    obtain ⟨x,rfl⟩ := rep a
    exact eq.mpr (U.all fun _ => IntModule.zsmul_natCast_eq_nsmul _ _)

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

instance : IsLinearOrder (Extension U G) where
  le_refl a := by
    obtain ⟨x,rfl⟩ := rep a
    exact U.all (fun i => le_refl (x i))
  le_trans a b c := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    obtain ⟨z,rfl⟩ := rep c
    intro h k
    exact U.mono (U.both h k) (fun _ p => le_trans p.1 p.2)
  le_antisymm a b := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    intro h k
    exact eq.mpr (U.mono (U.both h k) fun _ p => le_antisymm p.1 p.2)
  le_total a b := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    by_cases h : U.large (fun i => x i ≤ y i)
    · exact .inl h
    exact .inr (U.mono ((U.neg _).mpr h) fun i t =>
      (show x i ≤ y i ∨ y i ≤ x i from le_total).resolve_left t)

instance : LawfulOrderLT (Extension U G) where
  lt_iff a b := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    change U.large (fun i => x i < y i) ↔ U.large (fun i => x i ≤ y i) ∧
      ¬ U.large (fun i => y i ≤ x i)
    rw [← U.neg,← U.and_iff]
    exact U.congr (U.all fun _ => LawfulOrderLT.lt_iff _ _)

instance : OrderedAdd (Extension U G) where
  add_le_left_iff {a b} c := by
    obtain ⟨x,rfl⟩ := rep a
    obtain ⟨y,rfl⟩ := rep b
    obtain ⟨z,rfl⟩ := rep c
    exact U.congr (U.all fun _ => OrderedAdd.add_le_left_iff _)

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem divisible (d : Divisible G) : Divisible (Extension U G) := by
  intro n a
  obtain ⟨x,rfl⟩ := rep a
  obtain ⟨y,h⟩ := Classical.axiomOfChoice (fun i => d n (x i))
  exact ⟨pack U y,eq.mpr (U.all h)⟩

theorem saturated (d : Divisible G) (nz : Nonzero G) {cap : I → Nat} (tall : Tall U cap) :
    Saturated (Extension U G) := by
  intro a lo hi good
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun p => rep (a p))
  obtain ⟨x,hx,lx⟩ := realize U cap tall d nz f lo hi (by
    intro p q l h
    have t := good p q l h
    rw [hf p,hf q] at t
    exact t)
  refine ⟨pack U x,fun p l => ?_,fun p h => ?_⟩
  · rw [hf p]
    exact hx p l
  · rw [hf p]
    exact lx p h

end Extension
end EH26.Frame.Linear
