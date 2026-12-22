module

public import EH25.OptGrid
public import EH25.OptSeries

/-!
Error propagation for evaluating a fixed rational assignment.
All comparisons are uniform in the assignment and in the number of entries.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838.Core

private theorem total_shift {α : Type} (is : List α) (f g : α → Rat) (e : Rat)
    (h : ∀ i ∈ is, f i ≤ g i + e) :
    total is f ≤ total is g + (is.length : Rat)*e := by
  have a := total_le is f (fun i => g i + e) h
  rwa [total_add,total_const] at a

private theorem weighted_shift (is : List Nat) (w f g : Nat → Rat) (e : Rat) (he : 0 ≤ e)
    (hw : ∀ i ∈ is, 0 ≤ w i) (ht : total is w ≤ 1)
    (h : ∀ i ∈ is, f i ≤ g i + e) :
    weighted is w f ≤ weighted is w g + e := by
  have a := total_le is (fun i => w i * f i) (fun i => w i * g i + e * w i) (by
    intro i hi
    have := Rat.mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    grind)
  rw [total_add,total_mul] at a
  have b := Rat.mul_le_mul_of_nonneg_left ht he
  unfold weighted
  grind

private theorem weighted_upper (is : List Nat) (w f : Nat → Rat) (M : Rat) (hm : 0 ≤ M)
    (hw : ∀ i ∈ is, 0 ≤ w i) (ht : total is w ≤ 1)
    (h : ∀ i ∈ is, f i ≤ M) :
    weighted is w f ≤ M := by
  have a := weighted_shift is w f (fun _ => 0) M hm hw ht
    (fun i hi => by simpa only [Rat.zero_add] using h i hi)
  simpa only [weighted,Rat.mul_zero,total_const,Rat.zero_add] using a

def volumeError (B : Rat) (n : Nat) := 2*B*radius n

def evalError (B : Rat) (n : Nat) := error B (2*B) (volumeError B n) 0

namespace Menu
variable {u : Menu} {B : Rat} {p : Point} {n m : Nat}

private theorem part_law (hp : u.Domain p) (i : Nat) (hi : i ∈ u.d.entries)
    (g : Option Nat → Option Nat) (a : Option Nat) :
    let x := merge (padded u.d.letters) g (pad u.d.letters (p.law i)) a
    0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨hx,ht⟩ := (u.admissible hp).2.2 i hi
  exact merge_range _ _ _ (pad_nonneg _ _ hx ht)
    (by rw [pad_total]; exact Rat.le_refl) a

private theorem part_range (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n)
    (i : Nat) (hi : i ∈ u.d.entries) (g : Option Nat → Option Nat) :
    let v := partitionH u.d.letters (padded u.d.letters) g (atom n) (p.law i)
    0 ≤ v ∧ v ≤ 2*B := by
  let is := padded u.d.letters
  let x := merge is g (pad u.d.letters (p.law i))
  have e : ∀ a, 0 ≤ atom n (x a) ∧ atom n (x a) ≤ 2 :=
    fun a => atom_range n hn _ (part_law hp i hi g a).1 (part_law hp i hi g a).2
  have a := total_le is (fun _ => 0) (fun j => atom n (x j)) (fun j _ => (e j).1)
  have b := total_le is (fun j => atom n (x j)) (fun _ => 2) (fun j _ => (e j).2)
  rw [total_const,Rat.mul_zero] at a
  rw [total_const] at b
  have c : (is.length : Rat) ≤ B := h.size
  exact ⟨a,Rat.le_trans b (by grind)⟩

private theorem part_change (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n) (hm : n ≤ m)
    (i : Nat) (hi : i ∈ u.d.entries) (g : Option Nat → Option Nat) :
    let v := fun k => partitionH u.d.letters (padded u.d.letters) g (atom k) (p.law i)
    v m ≤ v n + B*radius n ∧ v n ≤ v m + B*radius n := by
  let is := padded u.d.letters
  let x := merge is g (pad u.d.letters (p.law i))
  have e := fun a => atom_cauchy hn hm (x a)
    (part_law hp i hi g a).1 (part_law hp i hi g a).2
  have a := total_shift is (atom m ∘ x) (atom n ∘ x) (radius n) (fun j _ => (e j).1)
  have b := total_shift is (atom n ∘ x) (atom m ∘ x) (radius n) (fun j _ => (e j).2)
  have c : (is.length : Rat)*radius n ≤ B*radius n :=
    Rat.mul_le_mul_of_nonneg_right h.size (Rat.le_of_lt (radius_pos n))
  change total is (atom m ∘ x) ≤ total is (atom n ∘ x) + B*radius n ∧
    total is (atom n ∘ x) ≤ total is (atom m ∘ x) + B*radius n
  grind

theorem charge_upper (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n) (j : Nat) :
    u.d.charge (atom n) p j ≤ 2*B := by
  apply weighted_upper _ _ _ _ (by have := h.pos; grind) hp.1.1 hp.1.2.1
  intro i hi
  have a := (part_range h hp hn i hi id).2
  have b := (part_range h hp hn i hi (u.d.prior i j)).1
  unfold Design.suffixH Design.priorH Design.finalH
  split <;> grind

theorem charge_cauchy (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n) (hm : n ≤ m)
    (j : Nat) :
    let v := fun k => u.d.charge (atom k) p j
    v m ≤ v n + volumeError B n ∧ v n ≤ v m + volumeError B n := by
  have z := Rat.mul_nonneg (show 0 ≤ B by have := h.pos; grind) (Rat.le_of_lt (radius_pos n))
  have hz : 0 ≤ volumeError B n := by unfold volumeError; grind
  constructor <;> apply weighted_shift _ _ _ _ _ hz hp.1.1 hp.1.2.1 <;>
    intro i hi <;>
    have a := part_change h hp hn hm i hi id <;>
    have b := part_change h hp hn hm i hi (u.d.prior i j) <;>
    unfold Design.suffixH Design.priorH Design.finalH volumeError <;>
    split <;> grind

theorem numerator_range (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n) :
    let x := u.d.sample (atom n) p
    0 ≤ x.N ∧ x.N ≤ 2*B*(2*B) := by
  have hb : 0 ≤ B := by have := h.pos; grind
  have hl : 0 ≤ 2*B := by grind
  let C := fun i => (u.d.chains i).cost (u.d.charge (atom n) p)
  have z : ∀ i, 0 ≤ C i := by
    intro i
    exact Rat.add_nonneg (longest_nonneg _ _) (longest_nonneg _ _)
  have a := total_le u.d.entries (fun _ => 0) (fun i => p.w i*C i)
    (fun i hi => Rat.mul_nonneg (hp.1.1 i hi) (z i))
  rw [total_const,Rat.mul_zero] at a
  refine ⟨a,weighted_upper _ _ C _ (Rat.mul_nonneg hl hl) hp.1.1 hp.1.2.1 ?_⟩
  intro i hi
  have b := longest_bound _ _ _ _ hb hl (h.lengths i hi).1 (charge_upper h hp hn)
  have c := longest_bound _ _ _ _ hb hl (h.lengths i hi).2 (charge_upper h hp hn)
  unfold C Chains.cost
  grind

end Menu
end EH25.Opt

namespace EH25.Opt
open Erdos838.Core

def scale (B : Rat) := B*(8+64*B)*(2*B)*10

def terms (B η : Rat) : Nat := (scale B / η).floor.toNat + 1

theorem terms_pos (B η : Rat) : 0 < terms B η := Nat.succ_pos _

theorem terms_ok (B η : Rat) (hη : 0 < η) : evalError B (terms B η) < η := by
  let n := terms B η
  have hp := Rat.natCast_pos.mpr (show 0 < n+1 by omega)
  have hf := Rat.lt_floor_add_one (scale B / η)
  have hg := Rat.intCast_le_intCast.mpr
    (show (scale B / η).floor + 1 ≤ ((n+1 : Nat) : Int) by unfold n terms; omega)
  rw [Rat.intCast_natCast] at hg
  have hl : scale B < η * ((n+1 : Nat) : Rat) :=
    (Rat.div_lt_iff' hη).mp (by grind)
  have e : evalError B n * ((n+1 : Nat) : Rat) = scale B := by
    have a : radius n * ((n+1 : Nat) : Rat) = 10 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
    unfold evalError error volumeError scale
    rw [Rat.mul_zero, Rat.add_zero, Rat.mul_assoc _ (2*B*radius n), Rat.mul_assoc _ (radius n), a]
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hp)
  rw [e]
  exact hl

/-- Using a larger entropy bound than needed permits the exact scalar
Lipschitz estimate (zero slack) at the chosen truncation. -/
def level (B : Rat) (n : Nat) := 4*(n:Rat)+2*B

namespace Menu

def mesh (u : Menu) (B : Rat) (n : Nat) (r : Rat) :=
  denominator u.d.entries.length u.d.letters.length (precision B (level B n) r)

theorem mesh_pos (u : Menu) (B : Rat) (n : Nat) (r : Rat) : 0 < u.mesh B n r :=
  denominator_pos _ _ _

end Menu
end EH25.Opt
