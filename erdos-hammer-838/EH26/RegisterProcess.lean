module

public import EH26.RegisterLaw

/-! Finite one-band tree law. A many-way observation or
cell split may be factored into binary questions. X records a complete
enriched trajectory. A realized tree is represented by its weighted
list of leaves with those trajectories, so a shared prefix can be read
from the corresponding leaf records. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo

inductive Process (X : Type)
  | finish (L : Law X)
  | draw (c : Coin) (l r : Process X)
  | split (c : Coin) (l r : Process X)

namespace Process
variable {X : Type}

def path : Process X → Law X
  | .finish L => L
  | .draw c l r | .split c l r => c.mix l.path r.path

/-- An ordinary question draws one continuation. A branch retains
both alternatives, with fresh independent draws in each. -/
def trees : Process X → Law (Law X)
  | .finish L => independent L (point ()) fun x _ => point x
  | .draw c l r => c.mix l.trees r.trees
  | .split c l r => independent l.trees r.trees c.mix

theorem marginal (P : Process X) (f : X → Rat) :
    P.trees.mean (fun T => T.mean f) = P.path.mean f := by
  induction P with
  | finish => simp only [trees,independent_mean,point_mean,path]
  | draw c l r a b => simp only [path,trees,Coin.mix_mean,a,b]
  | split c l r a b =>
    simp only [path,trees,independent_mean,Coin.mix_mean,Law.add,Law.constant,Law.scale,a,b]

/-- A selector is allowed to depend on the entire transcript. Its
position in the list fixes when it is exposed. -/
structure Test (X : Type) where
  take : X → Bool
  branch : Bool

def coin (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Coin :=
  let t := (a:Rat) + b
  have p := Rat.natCast_pos.mpr ha
  have q := Rat.natCast_pos.mpr hb
  have ht : 0 < t := by unfold t; grind
  ⟨a/t,b/t,div_p p ht,div_p q ht,by
    rw [Rat.div_def,Rat.div_def,← Rat.add_mul]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt ht)⟩

def node (b : Bool) (c : Coin) (l r : Process X) : Process X :=
  if b then .split c l r else .draw c l r

/-- The explicit prior at each node is the sublist satisfying the
prefix. Empty children are suppressed, including unary revelations. -/
def compile : List (Test X) → (xs : List X) → 0 < xs.length → Process X
  | [], xs, h => .finish (empirical xs h)
  | t::ts, xs, h =>
    let l := xs.filter t.take
    let r := xs.filter (fun x => !t.take x)
    if hl : 0 < l.length then
      if hr : 0 < r.length then
        node t.branch (coin l.length r.length hl hr) (compile ts l hl) (compile ts r hr)
      else compile ts l hl
    else compile ts xs h

theorem split_total (xs : List X) (p : X → Bool) (f : X → Rat) :
    total (xs.filter p) f + total (xs.filter fun x => !p x) f = total xs f := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,total]
    cases h : p x <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,
      if_true,total] <;> grind

private theorem mix_empirical (l r xs : List X) (hl : 0 < l.length) (hr : 0 < r.length)
    (hx : 0 < xs.length) (f : X → Rat)
    (part : total l f + total r f = total xs f)
    (len : (l.length:Rat) + r.length = xs.length) :
    ((coin _ _ hl hr).mix (empirical l hl) (empirical r hr)).mean f =
    (empirical xs hx).mean f := by
  rw [Coin.mix_mean,empirical_mean,empirical_mean,empirical_mean]
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hl))
  have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hr))
  simp only [coin,Rat.div_def,len]
  rw [← part]
  grind

theorem compiled (ts : List (Test X)) (xs : List X) (hx : 0 < xs.length) (f : X → Rat) :
    (compile ts xs hx).path.mean f = (empirical xs hx).mean f := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    let l := xs.filter t.take
    let r := xs.filter fun x => !t.take x
    have part : total l f + total r f = total xs f := split_total xs t.take f
    have len := split_total xs t.take (fun _ => 1)
    simp only [total_const,Rat.mul_one] at len
    rw [compile]
    dsimp only
    split
    · rename_i hl
      split
      · rename_i hr
        have e := mix_empirical l r xs hl hr hx f part len
        rw [Coin.mix_mean] at e
        unfold node
        split <;> rw [path,Coin.mix_mean,ih,ih] <;> exact e
      · rename_i hr
        have z : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hr)
        change (l.length:Rat) + r.length = xs.length at len
        rw [z,List.length_nil,Rat.natCast_ofNat,Rat.add_zero] at len
        rw [z,total,Rat.add_zero] at part
        rw [ih,empirical_mean,empirical_mean]
        change (l.length:Rat)⁻¹*total l f = _
        rw [part,len]
    · exact ih xs hx

end Process
end EH26.Registers
