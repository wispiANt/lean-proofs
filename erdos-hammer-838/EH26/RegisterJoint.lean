module

public import EH26.RegisterCensus
public import EH26.RegisterPrune

/-! Disintegration at the first register and uniformity of the band.
An empirical enumeration of the generated trees can use different
multiplicities in different classes. The tree law is required only
unconditionally. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X I : Type} [DecidableEq I]

theorem part_eq (xs : List X) (c : X → I) (f : I → Rat) (i : I) :
    total xs (fun x => if c x = i then f (c x) else 0) = freq xs c i * f i := by
  unfold freq merge
  rw [← total_right]
  apply total_eq
  intro x _
  split
  · rename_i h
    rw [h,Rat.one_mul]
  · rw [Rat.zero_mul]

theorem filter_total (xs : List X) (c : X → I) (f : X → Rat) (i : I) :
    total xs (fun x => if c x = i then f x else 0) = total (part xs c i) f := by
  unfold part
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : c x = i <;> simp [e,total,ih,Rat.zero_add]

/-- Realize a generated tree as a tree of one empirical class. The
register is shared by all leaves. -/
structure Joint (a : Account X I) (T : I → Type) (L : ∀ i, Law (T i))
    (p : Pruning (X × Nat)) (q : Nat) where
  many : 0 < q
  grid_eq : p.xs = grid a.xs (List.range q) Prod.mk
  tree : ∀ i, T i → Law (X × Nat)
  all : ∀ f : Law (X × Nat) → Rat,
    a.law.mean (fun i => (L i).mean (fun t => f (tree i t))) =
    (Process.compile p.fresh p.xs p.pos).trees.mean f
  read : ∀ i t z, Occurs (tree i t) z → a.cls z.1 = i

namespace Joint
variable {a : Account X I} {T : I → Type} {L : ∀ i, Law (T i)}
  {p : Pruning (X × Nat)} {q : Nat} (w : Joint a T L p q)

theorem disintegrate (i : I) (f : X × Nat → Rat) :
    (q:Rat)*a.weight i*(L i).mean (fun t => (w.tree i t).mean f) =
      total (part a.xs a.cls i) (fun x => total (List.range q) (fun j => f (x,j))) := by
  let g := fun z : X × Nat => if a.cls z.1 = i then f z else 0
  let h := fun j => (L j).mean (fun t => (w.tree j t).mean f)
  have e (j : I) : (L j).mean (fun t => (w.tree j t).mean g) = if j = i then h j else 0 := by
    by_cases c : j = i
    · rw [if_pos c]
      apply congr_mean
      intro t _
      apply congr_mean
      intro z hz
      rw [show g z = _ from if_pos ((w.read j t z hz).trans c)]
    · rw [if_neg c,← (L j).constant 0]
      apply congr_mean
      intro t _
      rw [← (w.tree j t).constant 0]
      apply congr_mean
      intro z hz
      exact if_neg (fun eq => c ((w.read j t z hz).symm.trans eq))
  have b := w.all (fun tree => tree.mean g)
  simp only [e,Process.marginal,Process.compiled] at b
  rw [Account.law,empirical_mean,mapped,part_eq a.xs a.cls h i,List.length_map,
    empirical_mean] at b
  have z := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p.pos))
  have y := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr a.pos))
  have d := congrArg ((p.xs.length:Rat) * ·) b
  rw [← Rat.mul_assoc (p.xs.length:Rat) (p.xs.length:Rat)⁻¹,z,Rat.one_mul,w.grid_eq,
    grid_len,List.length_range,Rat.natCast_mul,grid_sum] at d
  have m (x : X) : total (List.range q) (fun j => g (x,j)) =
      if a.cls x = i then total (List.range q) (fun j => f (x,j)) else 0 := by
    by_cases k : a.cls x = i <;> simp [g,k,total_const]
  simp only [m] at d
  rw [filter_total] at d
  change (q:Rat)*freq a.xs a.cls i*h i = _
  rw [← d]
  grind

theorem removed (loss : ∀ i, T i → Rat)
    (actual : ∀ i t, loss i t ≤ p.removed (w.tree i t)) :
    a.law.mean (fun i => (L i).mean (loss i)) ≤ (p.B:Rat)*p.ρ+p.extra := by
  apply Rat.le_trans _ p.bound
  rw [← w.all]
  exact mono _ (fun i _ => mono _ (fun t _ => actual i t))

end Joint
end EH26.Registers
