module

public import EH26.ExtractBands
public import EH26.GeoSuccessive
public import EH26.MarkerDrawing

/-! An optional constructor for the per-tree premise of Bands.
Only the horizontal order and signs of the actual representatives
are needed in transporting the two geometric chain budgets. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt Geo Geo.Words Geo.Words.Game.Marker EH25.Geo.Cutting

variable {a : Copy} {R : Drawing} {k d : Nat}

theorem representative_chain (support : R.Support a) (s : Bool) {xs : List Nat}
    (sub : xs.Sublist (List.range (a.code.last+1))) (valid : a.code.turns s xs = true) :
    Homogeneous (xs.map R.point) (dir s) := by
  have ord := List.Pairwise.sublist sub List.pairwise_lt_range
  have o : Ordered (xs.map R.point) := by
    apply List.pairwise_map.mpr
    apply ord.imp_of_mem
    intro x y _ hy xy
    exact support.left _ _ xy (Nat.le_of_lt_succ (List.mem_range.mp (sub.subset hy)))
  apply (successive o _).mp
  clear o
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have tail := List.sublist_of_cons_sublist sub
    have time := (List.pairwise_cons.mp ord).2
    specialize ih tail
    cases xs with
    | nil => trivial
    | cons y ys =>
      cases ys with
      | nil => trivial
      | cons z zs =>
        simp only [Code.turns,Bool.and_eq_true,beq_iff_eq] at valid
        have xy := (List.pairwise_cons.mp ord).1 y (by simp)
        have yz := (List.pairwise_cons.mp time).1 z (by simp)
        have hz := Nat.le_of_lt_succ (List.mem_range.mp (sub.subset (show z ∈ x::y::z::zs by simp)))
        have h := support.sign _ _ _ xy yz hz
        rw [valid.1] at h
        exact ⟨h,ih valid.2 time⟩

def lengthSum (gap : Nat → Nat → Rat) : List Nat → Rat
  | x :: y :: xs => gap x y + lengthSum gap (y::xs)
  | _ => 0

/-- The raw lower bound on pair gaps implies the discounted estimate. -/
theorem edge_charge (hk : 8 ≤ k) {j : Nat} (hj : 1 ≤ j) {v : Rat}
    (e : (price k j - eta k) * d ≤ v) :
    price k j * discount k * d ≤ v := by
  have a : (1:Rat) ≤ j := Rat.natCast_le_natCast.mpr hj
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (eta_pos hk))
  have c : price k j * discount k ≤ price k j - eta k := by
    unfold price discount eta at *
    grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right c Rat.natCast_nonneg) e

structure Charges (k d : Nat) (a : Copy) (R : Drawing) (budget : Rat) where
  support : R.Support a
  gap : Nat → Nat → Rat
  bound : Bool → Rat
  split : ∀ x y, x < y → y ≤ a.code.last →
    (price k (a.code.edge x y) - eta k) * d ≤ gap x y
  budgeted : ∀ s (xs : List Nat), xs.Sublist (List.range (a.code.last+1)) →
    Homogeneous (xs.map R.point) (dir s) → lengthSum gap xs ≤ bound s
  combined : bound true + bound false ≤ budget

namespace Charges
variable {budget : Rat} (h : Charges k d a R budget)

theorem chain (hk : 8 ≤ k) (legal : a.code.Legal k (cap k)) {xs : List Nat}
    (sub : xs.Sublist (List.range (a.code.last+1))) :
    total (a.code.charges xs) (price k) * discount k * d ≤ lengthSum h.gap xs := by
  induction xs with
  | nil => simp [Code.charges,total,lengthSum,Rat.le_refl]
  | cons x xs ih =>
    cases xs with
    | nil => simp [Code.charges,total,lengthSum,Rat.le_refl]
    | cons y ys =>
      have t := ih (List.sublist_of_cons_sublist sub)
      have ord := List.Pairwise.sublist sub List.pairwise_lt_range
      have xy := (List.pairwise_cons.mp ord).1 y (by simp)
      have hy := Nat.le_of_lt_succ (List.mem_range.mp (sub.subset (show y ∈ x::y::ys by simp)))
      have e := edge_charge hk (a.code.edge_range legal xy hy).1 (h.split x y xy hy)
      rw [Code.charges,total,lengthSum]
      grind

theorem maximum (hk : 8 ≤ k) (legal : a.code.Legal k (cap k)) (s : Bool) :
    longest (price k) (a.code.runs s) * discount k * d ≤ h.bound s := by
  have zero : 0 ≤ h.bound s := h.budgeted _ [] (List.nil_sublist _) (by simp [Homogeneous])
  have one (e : List Nat) (he : e ∈ a.code.runs s) :
      total e (price k) * discount k * d ≤ h.bound s := by
    obtain ⟨xs,sub,turns,rfl⟩ := (a.code.mem_runs s e).mp he
    exact Rat.le_trans (h.chain hk legal sub)
      (h.budgeted _ _ sub (representative_chain h.support s sub turns))
  generalize a.code.runs s = es at *
  induction es with
  | nil => simpa [longest] using zero
  | cons e es ih =>
    have b := one e (by simp)
    have c := ih (fun x hx => one x (by simp [hx]))
    have mx (u v : Rat) : max u v = if u ≤ v then v else u := rfl
    rw [longest,mx]
    split <;> assumption

theorem perTree (hk : 8 ≤ k) (legal : a.code.Legal k (cap k))
    (w : Charges k d a R budget) :
    a.code.chains.cost (price k) * discount k * d ≤ budget := by
  have l := w.maximum hk legal true
  have r := w.maximum hk legal false
  have b := w.combined
  unfold Chains.cost Code.chains
  dsimp only
  grind

end Charges
end EH26.Extract
