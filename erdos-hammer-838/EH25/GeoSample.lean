module

public import EH25.GeoSlot

/-!
Construction of the finite sampling data from a class of trees.
Resources are a distinguished slope group and a list of used slots.
The one-tree statistics can be arbitrary bounded rational functions.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core Erdos838.Extraction

variable {T X J A B S G : Type}

theorem sum_total (f : T → Rat) (ts : List T) : sumOn f ts = total ts f := by
  induction ts <;> simp_all [sumOn,total]

def empirical (ts : List T) (nt : 0 < ts.length) : Law T where
  atoms := ts.map (fun t => (t,(ts.length:Rat)⁻¹))
  positive := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr nt)
  normal := by
    rw [sum_total,← total_map,List.map_map,total_map]
    exact (total_const ts (ts.length:Rat)⁻¹).trans
      (Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr nt)))

theorem empirical_mean (ts : List T) (nt : 0 < ts.length) (f : T → Rat) :
    (empirical ts nt).mean f = (ts.length:Rat)⁻¹*total ts f := by
  unfold Law.mean empirical
  rw [sum_total,← total_map,List.map_map,total_map]
  exact total_mul ts _ f

theorem empirical_rare (ts : List T) (nt : 0 < ts.length) (test : T → Bool)
    (p : Rat) (limit : ((ts.filter test).length:Rat) ≤ (ts.length:Rat)*p) :
    (empirical ts nt).mean (fun t => if test t then 1 else 0) ≤ p := by
  rw [empirical_mean,indicator]
  have e := Rat.mul_le_mul_of_nonneg_left limit
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr nt)))
  rwa [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr nt)),
    Rat.one_mul] at e

theorem empirical_mono (ts : List T) (nt : 0 < ts.length) (f g : T → Rat)
    (h : ∀ t ∈ ts, f t ≤ g t) : (empirical ts nt).mean f ≤ (empirical ts nt).mean g := by
  rw [empirical_mean,empirical_mean]
  exact Rat.mul_le_mul_of_nonneg_left (total_le ts _ _ h)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr nt)))

def centered (law : Law T) (f : T → Rat) (t : T) := f t - law.mean f

theorem centered_zero (law : Law T) (f : T → Rat) :
    law.mean (centered law f) = 0 := by
  have e : centered law f = fun t => f t + (-law.mean f) := by funext t; unfold centered;grind
  rw [e,law.add,law.constant]
  grind

theorem variance (ts : List T) (nt : 0 < ts.length) (f : T → Rat) (M : Rat)
    (bounds : ∀ t ∈ ts, 0 ≤ f t ∧ f t ≤ M) :
    let L := empirical ts nt
    L.mean (fun t => centered L f t * centered L f t) ≤ M*M := by
  let L := empirical ts nt
  have low : L.mean (fun _ => 0) ≤ L.mean f :=
    empirical_mono ts nt _ _ fun t ht => (bounds t ht).1
  have high : L.mean f ≤ L.mean (fun _ => M) :=
    empirical_mono ts nt _ _ fun t ht => (bounds t ht).2
  rw [L.constant] at low high
  have e : L.mean (fun t => centered L f t * centered L f t) ≤ L.mean (fun _ => M*M) := by
    apply empirical_mono
    intro t ht
    obtain ⟨a,b⟩ := bounds t ht
    let z := f t - L.mean f
    have n : 0 ≤ M-z := by unfold z; grind
    have m : 0 ≤ M+z := by unfold z; grind
    have := Rat.mul_nonneg n m
    change z*z ≤ M*M
    grind
  rwa [L.constant] at e

/-- The 'bits' bound is unnormalized, summed over all rows of all
trees. For a Shannon interpretation use the same row length N per
tree. Then k/N is the cutoff ρ and bits/(N |trees|) the slot budget. -/
structure Class (T X A B S G : Type) [DecidableEq A] [DecidableEq B]
    [DecidableEq S] [DecidableEq G] where
  trees : List T
  nt : 0 < trees.length
  supported : ∀ t, t ∈ trees
  rows : T → List X
  history : S → T → X → A
  branch : S → T → X → B
  slots : T → List S
  group : T → G
  width : Nat
  sparse : ∀ t, (slots t).length+1 ≤ width
  k : Nat
  positive : 0 < k
  split : ∀ t, ∀ s ∈ slots t, Split (rows t) (history s t) (branch s t) k
  bits : Nat
  entropy : ∀ s, 1 ≤ prod trees (fun t => like (rows t) (history s t) (branch s t)) *
    (2:Rat)^bits
  rate : Rat
  nonnegative : 0 ≤ rate
  groups : ∀ g, ((trees.filter (fun t => decide (group t = g))).length:Rat) ≤
    (trees.length:Rat)*rate
  small : (bits:Rat) ≤ k*((trees.length:Rat)*rate)

namespace Class
variable [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq G]
variable (c : Class T X A B S G)

def resources (t : T) : List (G ⊕ S) := .inl (c.group t) :: (c.slots t).map Sum.inr

def test : G ⊕ S → T → Bool
  | .inl g, t => decide (c.group t = g)
  | .inr s, t => decide (s ∈ c.slots t)

theorem rate_bound (r : G ⊕ S) :
    ((c.trees.filter (c.test r)).length:Rat) ≤ (c.trees.length:Rat)*c.rate := by
  cases r with
  | inl g => exact c.groups g
  | inr s =>
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr c.positive)
    apply Rat.le_trans _ c.small
    exact usage c.trees c.rows (c.history s) (c.branch s) (c.test (.inr s)) c.bits c.k
      (fun t _ h => c.split t s (of_decide_eq_true h)) (c.entropy s)

def law := empirical c.trees c.nt

def sampler (js : List J) (stat : J → T → Rat) (M : Rat)
    (bound : ∀ j, ∀ t ∈ c.trees, 0 ≤ stat j t ∧ stat j t ≤ M) :
    Sampling T J (G ⊕ S) where
  law := c.law
  js := js
  delta j := centered c.law (stat j)
  centered j := centered_zero c.law (stat j)
  V := M*M
  variance j := variance c.trees c.nt (stat j) M (bound j)
  uses := c.resources
  B := c.width
  sparse t := by simpa [resources] using c.sparse t
  p := c.rate
  prob := c.nonnegative
  hit r t := if c.test r t then 1 else 0
  nonnegative _ _ := by split <;> decide
  detects r t hr := by
    have e : c.test r t = true := by
      cases r <;> simp [resources,test] at hr ⊢ <;> grind
    rw [if_pos e]; exact Rat.le_refl
  rare r := empirical_rare c.trees c.nt (c.test r) c.rate (c.rate_bound r)

def Apart (t u : T) := c.group t ≠ c.group u ∧ ∀ s ∈ c.slots t, s ∉ c.slots u

theorem sample (js : List J) (stat : J → T → Rat) (M : Rat)
    (bound : ∀ j, ∀ t ∈ c.trees, 0 ≤ stat j t ∧ stat j t ≤ M)
    (n : Nat) (z : Rat) (positive : 0 < z)
    (room : (n:Rat)*((js.length:Rat)*(M*M) +
      (z*z)*((n:Rat)*((c.width:Rat)*c.rate))) < z*z) :
    ∃ ts, ts.length = n ∧ (∀ t ∈ ts, t ∈ c.trees) ∧ ts.Pairwise c.Apart ∧
      ∀ j ∈ js, -z < total ts (stat j) - (n:Rat)*c.law.mean (stat j) ∧
        total ts (stat j) - (n:Rat)*c.law.mean (stat j) < z := by
  obtain ⟨ts,sz,good,err⟩ := (c.sampler js stat M bound).sample n z positive (sq_nn M) room
  refine ⟨ts,sz,fun t _ => c.supported t,?_,?_⟩
  · apply List.Pairwise.imp _ good
    intro t u hu
    change ∀ r ∈ c.resources t, r ∉ c.resources u at hu
    constructor
    · intro eq
      apply hu (.inl (c.group t)) (by simp [resources])
      simp [resources,eq]
    · intro s hs ht
      apply hu (.inr s) (by simp [resources,hs])
      simp [resources,ht]
  · intro j hj
    have e := err j hj
    change -z < sumOn (centered c.law (stat j)) ts ∧
      sumOn (centered c.law (stat j)) ts < z at e
    rw [sum_total] at e
    unfold centered at e
    rwa [total_sub,total_const,sz] at e

end Class
end EH25.Geo
