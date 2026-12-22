module

public import EH25.OptEval
public import EH25.OptExact

/-!
Compute exact codes for the denominator parameter S and numerator N.
Their ratio generally has no representation as a single logarithm.
-/

@[expose] public section
namespace EH25.Opt.Log.Bit
open Erdos838.Core

def sum {α : Type} (F : α → Bit) : List α → Bit
  | [] => zero
  | x :: xs => (F x).add (sum F xs)

theorem sum_match {α : Type} (xs : List α) (F : α → Bit) (f : Nat → α → Rat)
    (h : ∀ x ∈ xs, (F x).Match (fun n => f n x)) :
    (sum F xs).Match (fun n => total xs (f n)) := by
  induction xs with
  | nil => exact zero_match
  | cons x xs ih => exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

def weightedSum (is : List Nat) (w : Nat → Rat) (F : Nat → Bit) : Bit :=
  sum (fun i => times (w i) (F i)) is

theorem weighted_match (is : List Nat) (w : Nat → Rat) (F : Nat → Bit) (f : Nat → Nat → Rat)
    (hw : ∀ i ∈ is, 0 ≤ w i) (h : ∀ i ∈ is, (F i).Match (fun n => f n i)) :
    (weightedSum is w F).Match (fun n => weighted is w (f n)) :=
  sum_match is _ (fun n i => w i * f n i) (fun i hi => (h i hi).times (hw i hi))

def bestRun (F : Nat → Bit) : List (List Nat) → Bit
  | [] => zero
  | e :: es => (sum F e).larger (bestRun F es)

theorem best_match (F : Nat → Bit) (f : Nat → Nat → Rat)
    (h : ∀ j, (F j).Match (fun n => f n j)) (es : List (List Nat)) :
    (bestRun F es).Match (fun n => longest (f n) es) := by
  induction es with
  | nil => exact zero_match
  | cons e es ih => exact (sum_match e F f (fun j _ => h j)).larger ih

def part (is : List Nat) (x : Nat → Rat) (g : Option Nat → Option Nat) :=
  sum (fun j => point (merge (padded is) g (pad is x) j)) (padded is)

theorem part_match (is : List Nat) (x : Nat → Rat) (g : Option Nat → Option Nat)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1) :
    (part is x g).Match (fun n => partitionH is (padded is) g (atom n) x) := by
  have e := merge_range (padded is) g (pad is x) (pad_nonneg is x hx ht)
    (by rw [pad_total]; exact Rat.le_refl)
  exact sum_match _ _ (fun n i => atom n (merge (padded is) g (pad is x) i))
    (fun i _ => point_match (e i).1 (e i).2)

end EH25.Opt.Log.Bit

namespace EH25.Opt.Menu
open Erdos838.Core Log

variable (u : Menu) (p : Point)

def exactSuffix (j i : Nat) :=
  let a := Bit.part u.d.letters (p.law i) id
  if j = 0 then a else a.sub (Bit.part u.d.letters (p.law i) (u.d.prior i j))

def exactCharge (j : Nat) :=
  Bit.weightedSum u.d.entries p.w (u.exactSuffix p j)

def exactCost (i : Nat) :=
  (Bit.bestRun (u.exactCharge p) (u.d.chains i).cups).add
    (Bit.bestRun (u.exactCharge p) (u.d.chains i).caps)

def exactN := Bit.weightedSum u.d.entries p.w (u.exactCost p)
def exactS := u.exactCharge p 0

variable {u p} {B : Rat}

theorem suffix_match (h : u.Regular B) (hp : u.Domain p) (j i : Nat) (hi : i ∈ u.d.entries) :
    (u.exactSuffix p j i).Match (fun n => u.d.suffixH (atom n) p j i) := by
  obtain ⟨hx,ht⟩ := (u.admissible hp).2.2 i hi
  have a := Bit.part_match u.d.letters (p.law i) id hx ht
  have b := Bit.part_match u.d.letters (p.law i) (u.d.prior i j) hx ht
  by_cases hj : j = 0
  · have e : ∀ x : Rat, x - 0 = x := by intro x; grind
    simp only [exactSuffix,hj,if_true, Design.suffixH,Design.finalH,Design.priorH,e]
    exact a
  · simp only [exactSuffix,if_neg hj, Design.suffixH,Design.finalH,Design.priorH]
    apply a.sub b
    intro n hn
    have hz := (anchors n hn 0 0 (by simp)).zero
    have hm := entropy_merge _ _ _ (atom_bound n hn _ Rat.le_refl) hz
      (pad_nonneg _ _ hx ht) (by rw [pad_total]; exact Rat.le_refl) h.letters (h.labels i hi j)
    rw [← identity_entropy _ (pad u.d.letters (p.law i)) h.letters] at hm
    exact hm

theorem charge_match (h : u.Regular B) (hp : u.Domain p) (j : Nat) :
    (u.exactCharge p j).Match (fun n => u.d.charge (atom n) p j) :=
  Bit.weighted_match _ _ _ (fun n => u.d.suffixH (atom n) p j) hp.1.1 (suffix_match h hp j)

theorem cost_match (h : u.Regular B) (hp : u.Domain p) (i : Nat) :
    (u.exactCost p i).Match (fun n => (u.d.chains i).cost (u.d.charge (atom n) p)) := by
  have e := Bit.best_match (u.exactCharge p) (fun n => u.d.charge (atom n) p) (charge_match h hp)
  exact (e _).add (e _)

theorem exact_match (h : u.Regular B) (hp : u.Domain p) :
    (u.exactS p).Match (fun n => (u.d.sample (atom n) p).S) ∧
    (u.exactN p).Match (fun n => (u.d.sample (atom n) p).N) :=
  ⟨charge_match h hp 0,Bit.weighted_match _ _ _
    (fun n i => (u.d.chains i).cost (u.d.charge (atom n) p)) hp.1.1
    (fun i _ => cost_match h hp i)⟩

end EH25.Opt.Menu
