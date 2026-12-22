module

public import EH26.RegisterBox

/-! Simultaneous bookkeeping for all bands in the finite experiment.
Each listed event uses its own old base and register. Inactive events
may be padded with constant cells. -/

@[expose] public section
namespace EH26.Registers
open EH25.Geo Erdos838.Core
variable {X I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem prod_swap (xs : List X) (is : List I) (f : X → I → Rat) :
    prod xs (fun x => prod is (f x)) = prod is (fun i => prod xs (fun x => f x i)) := by
  induction xs with
  | nil => simp only [prod,prod_const,one_pow]
  | cons x xs ih => simp only [prod,prod_mul,ih]

private theorem prod_indicator (is : List I) (u : is.Nodup) (j : I) (a : Rat) :
    prod is (fun i => if j = i then a else 1) = if j ∈ is then a else 1 := by
  induction is with
  | nil => simp [prod]
  | cons i is ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp u
    rw [prod,ih t]
    by_cases e : j = i <;> simp [e,h]

def part (xs : List X) (c : X → I) (i : I) := xs.filter (fun x => decide (c x = i))

theorem prod_group (xs : List X) (is : List I) (c : X → I) (u : is.Nodup)
    (cover : ∀ x ∈ xs, c x ∈ is) (f : X → Rat) :
    prod is (fun i => prod (part xs c i) f) = prod xs f := by
  induction xs with
  | nil => simp [part,prod,prod_const,one_pow]
  | cons x xs ih =>
    have e (i : I) : prod (part (x::xs) c i) f =
        (if c x = i then f x else 1) * prod (part xs c i) f := by
      by_cases h : c x = i <;> simp [part,h,prod]
    simp only [e,prod_mul,prod_indicator is u,if_pos (cover x (by simp)),
      ih (fun y hy => cover y (by simp [hy])),prod]

theorem total_part (xs : List X) (is : List I) (c : X → I) (u : is.Nodup)
    (cover : ∀ x ∈ xs, c x ∈ is) (f : X → Rat) :
    total is (fun i => total (part xs c i) f) = total xs f := by
  rw [← merge_total xs is c f u cover]
  apply total_eq
  intro i _
  unfold part merge
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have j := ih (fun y hy => cover y (by simp [hy]))
    by_cases h : c x = i <;> simp [h,total,j,Rat.zero_add]

theorem freq_len (xs : List X) (c : X → I) (i : I) :
    freq xs c i = (part xs c i).length := by
  unfold part freq merge
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : c x = i <;>
      simp [h,total,ih,Rat.zero_add,Rat.natCast_add,Rat.add_comm]

abbrev Event (X : Type) := Exposure X Nat Nat Nat Nat

def before (xs : List X) (e : Event X) (x : X) := prob xs e.base e.cell x (e.cell x)
def after (xs : List X) (e : Event X) (x : X) :=
  prob xs (pair e.base e.register) e.cell x (e.cell x)

private theorem ratio_event (xs : List X) (e : Event X) :
    e.loss xs * prod xs (before xs e) = prod xs (after xs e) :=
  gain_eq xs _ _ _

/-- Time and band may both enter the base. The list of selected
schedules is not required to use the one-band histories as its full
contexts. Balance is tested only on the resulting one-band factors. -/
structure Account (X I : Type) [DecidableEq I] where
  xs : List X
  pos : 0 < xs.length
  cls : X → I
  ids : List I
  unique : ids.Nodup
  cover : ∀ x ∈ xs, cls x ∈ ids
  slots : List Nat
  events : Nat → List (Event X)
  seen : ∀ s ∈ slots, ∀ e ∈ events s, ∀ x ∈ xs, ∀ y ∈ xs, e.register x = e.register y → cls x = cls y

namespace Account
variable (a : Account X I)

def all := (a.slots.map a.events).flatten

def old (s : Nat) (x : X) := prod (a.events s) (fun e => before a.xs e x)
def fresh (s : Nat) (x : X) := prod (a.events s) (fun e => after a.xs e x)

def grouped (f : Nat → X → Rat) (i : I) (s : Nat) := prod (part a.xs a.cls i) (f s)
def joint (f : Nat → X → Rat) := prod a.ids fun i => prod a.slots (a.grouped f i)

theorem order (i : I) {s : Nat} (hs : s ∈ a.slots) :
    a.grouped a.old i s ≤ a.grouped a.fresh i s := by
  unfold grouped old fresh
  rw [prod_swap,prod_swap (part a.xs a.cls i)]
  apply prod_le
  intro e he
  constructor
  · exact Rat.le_of_lt (prod_pos _ _ (fun x hx => prob_p a.xs _ _ x (List.mem_filter.mp hx).1))
  · apply class_nonnegative
    intro x hx y hy eq
    rw [a.seen s hs e he x hx y hy eq]

theorem expanded (f : Event X → X → Rat) :
    a.joint (fun s x => prod (a.events s) (fun e => f e x)) =
      prod a.all (fun e => prod a.xs (f e)) := by
  unfold joint grouped all
  rw [prod_swap,prod_flatten,prod_map]
  apply prod_eq
  intro s _
  rw [prod_group a.xs a.ids a.cls a.unique a.cover,prod_swap]

theorem ratio :
    prod a.all (fun e => e.loss a.xs) * a.joint a.old = a.joint a.fresh := by
  unfold old fresh
  rw [expanded,expanded,← prod_mul]
  exact prod_eq _ _ _ (fun e _ => ratio_event a.xs e)

structure Selection (r bits : Nat) where
  register : X → Nat
  names : List Nat
  nd : names.Nodup
  covers : ∀ x ∈ a.xs, register x ∈ names
  many : 0 < names.length
  family : List (List (Event X))
  ordered : ∀ es ∈ family, es.Pairwise (Follows a.xs)
  read : ∀ es ∈ family, ∀ e ∈ es, ∀ x ∈ a.xs, ∀ y ∈ a.xs, register x = register y →
    e.register x = e.register y
  balanced : (family.flatten.map (fun e => e.loss a.xs)).Perm
    (List.replicate r (a.all.map (fun e => e.loss a.xs))).flatten
  budget : prod family.flatten (fun e => e.noise a.xs) *
      ((names.length:Rat)^a.xs.length)^family.length ≤ (2:Rat)^bits

theorem loss {r bits : Nat} (c : a.Selection r bits) :
    (a.joint a.fresh)^r ≤ (a.joint a.old)^r * (2:Rat)^bits := by
  have t := Rat.le_trans (selected a.xs c.register c.names c.nd c.covers c.many
    c.family c.ordered c.read r _ c.balanced) c.budget
  rw [prod_map] at t
  have p : 0 ≤ a.joint a.old := by
    unfold old
    rw [expanded]
    exact Rat.le_of_lt (prod_pos _ _ (fun e _ => like_p a.xs e.base e.cell))
  rw [← a.ratio,pow_mul,Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_left t (Rat.pow_nonneg p)

end Account
end EH26.Registers
