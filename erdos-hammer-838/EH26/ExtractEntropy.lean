module

public import EH25.OptCompleteness
public import EH26.ExtractCopies

/-! Use rational truncations of the actual partition entropies. The top
suffix is S because all active letters share a block there. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def letters (k : Nat) := List.range (cap k - 1)
def unit (k : Nat) : Rat := 1/(k:Rat)
def price (k j : Nat) : Rat := (j:Rat)*unit k

structure Row where
  code : Code
  law : Nat → Rat

def Row.Valid (k : Nat) (r : Row) : Prop :=
  r.code ∈ Code.codes k (cap k) ∧ Law (letters k) r.law ∧
  ((letters k).all fun a => decide (a < r.code.last) || decide (r.law a = 0)) = true

def stat (k m j : Nat) (r : Row) : Rat :=
  partitionH (letters k) (padded (letters k)) id (atom m) r.law -
    if j = 0 then 0 else
      partitionH (letters k) (padded (letters k)) (r.code.prior j) (atom m) r.law

def tariff (k : Nat) (r : Row) := r.code.chains.cost (price k)

theorem tariff_nonneg (k : Nat) (r : Row) : 0 ≤ tariff k r :=
  Rat.add_nonneg (longest_nonneg _ _) (longest_nonneg _ _)

variable {k m : Nat} {r : Row}

theorem Row.Valid.legal (h : r.Valid k) : r.code.Legal k (cap k) :=
  ((Code.codes_iff ..).mp h.1).1

theorem distinct (k : Nat) : (padded (letters k)).Nodup := by
  rw [padded,List.nodup_cons]
  exact ⟨by simp,List.Pairwise.map some (fun i j h e => h (Option.some.inj e)) List.nodup_range⟩

theorem stat_bounds (h : r.Valid k) (hm : 0 < m) (j : Nat) :
    0 ≤ stat k m j r ∧ stat k m j r ≤ 2*(cap k : Rat) := by
  let I := letters k
  let P := padded I
  let x := pad I r.law
  have nn : ∀ a ∈ P, 0 ≤ x a := pad_nonneg _ _ h.2.1.1 h.2.1.2.1
  have sum : total P x ≤ 1 := by rw [show total P x = 1 from pad_total I r.law]; exact Rat.le_refl
  have bounds (g : Option Nat → Option Nat) :
      0 ≤ partitionH I P g (atom m) r.law ∧
      partitionH I P g (atom m) r.law ≤ 2*(cap k : Rat) := by
    have e := fun a => atom_range m hm _ (merge_range P g x nn sum a).1
      (merge_range P g x nn sum a).2
    have a := total_le P (fun _ => 0) (fun j => atom m (merge P g x j)) (fun j _ => (e j).1)
    have b := total_le P (fun j => atom m (merge P g x j)) (fun _ => 2) (fun j _ => (e j).2)
    rw [total_const,Rat.mul_zero] at a
    rw [total_const] at b
    have c : (P.length:Rat) ≤ cap k := by
      apply Rat.natCast_le_natCast.mpr
      simp only [P,padded,I,letters,List.length_cons,List.length_map,List.length_range]
      have := cap_pos k
      omega
    exact ⟨a,Rat.le_trans b (by grind)⟩
  have hz := (anchors m hm 0 0 (by simp)).zero
  have e := entropy_merge P x (r.code.prior j) (atom_bound m hm _ Rat.le_refl)
    hz nn sum (distinct k) (r.code.prior_mem _ (cap_pos k) j)
  rw [← identity_entropy P x (distinct k)] at e
  change partitionH I P (r.code.prior j) (atom m) r.law ≤ partitionH I P id (atom m) r.law at e
  have a := bounds id
  have b := bounds (r.code.prior j)
  change 0 ≤ partitionH I P id (atom m) r.law - (if j = 0 then 0 else
    partitionH I P (r.code.prior j) (atom m) r.law) ∧
    partitionH I P id (atom m) r.law - (if j = 0 then 0 else
    partitionH I P (r.code.prior j) (atom m) r.law) ≤ 2*(cap k:Rat)
  split <;> grind

/-- Block argument adapted from CompressMenu.collapse. -/
theorem top (h : r.Valid k) (hm : 0 < m) :
    stat k m (k-1) r = stat k m 0 r := by
  let P := padded (letters k)
  let x := pad (letters k) r.law
  let g := r.code.prior (k-1)
  have single : ∀ y ∈ P, x y ≠ 0 → g y = none := by
    intro y hy hy'
    have rank : Code.rank y ≤ r.code.last := by
      cases y with
      | none => exact Nat.zero_le _
      | some l =>
        have hl : l ∈ letters k := by simpa [P,padded] using hy
        have ok := List.all_eq_true.mp h.2.2 l hl
        change r.law l ≠ 0 at hy'
        simp [hy'] at ok
        exact ok
    have e := r.code.same_block (Nat.zero_le (Code.rank y)) (k-1)
    have u := (r.code.edge_le (Nat.zero_le (Code.rank y)) (k-1)).mpr (by
      intro i _ hi
      have := (h.legal.2 i (by omega)).2
      omega)
    rw [show g y = Code.letter (r.code.block (k-1) (Code.rank y)) from rfl, ← e.mpr u]
    rfl
  have mass : ∀ y : Option Nat, merge P g x y = if y = none then 1 else 0 := by
    intro y
    unfold merge
    split
    · next ey =>
      rw [← show total P x = 1 from pad_total _ _]
      apply Compress.total_eq
      intro z hz
      by_cases e : x z = 0
      · simp [e]
      · simp [ey,single z hz e]
    · next ey =>
      rw [Compress.total_eq (g := fun _ => 0) (by
        intro z hz
        by_cases e : x z = 0
        · simp [e]
        · simp [single z hz e,Ne.symm ey]),total_const,Rat.mul_zero]
  have z : partitionH (letters k) P g (atom m) r.law = 0 := by
    change total P (fun a => atom m (merge P g x a)) = 0
    rw [Compress.total_eq (g := fun _ => 0) (by
      intro y _
      rw [mass]
      split
      · simp [atom,Log.series_one,Rat.div_def]
      · exact (anchors m hm 0 0 (by simp)).zero),total_const,Rat.mul_zero]
  unfold stat
  rw [if_pos (rfl : (0:Nat) = 0)]
  split
  · rfl
  · rw [z]

end EH26.Extract
