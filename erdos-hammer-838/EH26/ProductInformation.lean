module

public import EH26.ProductMoment

/-! Truncated information of a letter conditional on its block. The mean
is exactly the evaluator's suffix times the normalization at this precision.
A coarse second moment bound suffices and is independent of precision. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo

abbrev Observe := Nat → Letter → Letter

def coarse (as : List Letter) (q : Row) (f : Observe) : Row :=
  fun r x => merge as (f r) (q r) (f r x)

def info (as : List Letter) (q : Row) (f : Observe) (n : Nat) : Row :=
  fun r x => series (q r x) n - series (coarse as q f r x) n

def magnitude (as : List Letter) (q : Row) (r : Nat) := total as fun x => (q r x)⁻¹

variable {as : List Letter} {rs : List Nat} {q : Row}

structure Distribution (as : List Letter) (rs : List Nat) (q : Row) : Prop where
  nonneg : ∀ r ∈ rs, ∀ x ∈ as, 0 ≤ q r x
  normal : ∀ r ∈ rs, total as (q r) = 1

namespace Distribution
variable (h : Distribution as rs q)
include h

theorem range (f : Observe) {r : Nat} (hr : r ∈ rs) {x : Letter} (hx : x ∈ as) :
    q r x ≤ coarse as q f r x ∧ coarse as q f r x ≤ 1 := by
  refine ⟨?_,(merge_range _ _ _ (h.nonneg r hr)
    (by rw [h.normal _ hr]; exact Rat.le_refl) _).2⟩
  have a := Cutting.item_le (w:=fun y => if f r y = f r x then q r y else 0)
    (fun y hy => by split; · exact h.nonneg r hr _ hy
                    · exact Rat.le_refl) hx
  simpa only [if_true] using! a

theorem second (f : Observe) (n : Nat) (r : Nat) (hr : r ∈ rs) :
    total as (fun x => q r x * (info as q f n r x * info as q f n r x)) ≤ magnitude as q r := by
  apply total_le
  intro x hx
  obtain ⟨a,b⟩ := h.range f hr hx
  have p := h.nonneg r hr x hx
  have t := Rat.le_trans a b
  have c := (series_change _ _ p b a n).1
  have d := (series_range _ (Rat.le_trans p a) b n).1
  have e := raw_bound _ p t n
  by_cases z : q r x = 0
  · simp only [z,Rat.zero_mul,Rat.inv_zero]; exact Rat.le_refl
  have pp : 0 < q r x := by grind
  have u := Rat.mul_nonneg p (show 0 ≤ info as q f n r x by unfold info; grind)
  have v := Rat.mul_nonneg p d
  have l : q r x * info as q f n r x ≤ 1 := by unfold info; grind
  have w := Rat.mul_le_mul_of_nonneg_right l u
  apply Rat.le_of_mul_le_mul_left _ pp
  rw [Rat.mul_inv_cancel _ z]
  grind

theorem constant (r : Nat) (hr : r ∈ rs) (x : Letter) :
    coarse as q (fun _ _ => none) r x = 1 := by
  simpa only [coarse,merge,if_true] using h.normal r hr

omit h in
theorem average (f : Observe) (ha : as.Nodup)
    (r : Nat) (hf : ∀ x ∈ as, f r x ∈ as)
    {n : Nat} (hn : 0 < n) :
    weighted as (q r) (info as q f n r) =
      (entropy as (atom n) (q r) - entropy as (atom n) (merge as (f r) (q r))) * norm n := by
  let g := merge as (f r) (q r)
  have e : total as (fun x => q r x * series (g (f r x)) n) =
      entropy as (atom n) g * norm n := by
    rw [← merge_total as as (f r) _ ha hf]
    unfold entropy
    rw [← total_right]
    apply total_eq
    intro x _
    rw [atom_mul n hn]
    unfold merge
    change _ = total as (fun y => if f r y = x then q r y else 0) * _
    rw [← total_right]
    apply total_eq
    intro y _
    split
    · next s => simp only [s]
    · rw [Rat.zero_mul]
  have t : total as (fun x => q r x * series (q r x) n) = entropy as (atom n) (q r)*norm n := by
    unfold entropy
    rw [← total_right]
    exact total_eq _ _ _ (fun _ _ => (atom_mul n hn _).symm)
  have z : weighted as (q r) (info as q f n r) =
      total as (fun x => q r x * series (q r x) n) -
      total as (fun x => q r x * series (g (f r x)) n) := by
    rw [← total_sub]
    apply total_eq
    intro x _
    change q r x * (series (q r x) n - series (g (f r x)) n) = _
    grind
  rw [z,e,t]
  grind

theorem average_zero (r : Nat) (hr : r ∈ rs) {n : Nat} (hn : 0 < n) :
    weighted as (q r) (info as q (fun _ _ => none) n r) =
      entropy as (atom n) (q r)*norm n := by
  unfold entropy
  rw [← total_right]
  apply total_eq
  intro x _
  simp only [info,h.constant _ hr,Log.series_one,atom_mul n hn]
  grind

end Distribution

/-- Evaluating with coordinate copies indexed by their slope ranks. -/
def alphabet (u : Menu) := padded u.d.letters
def inputs (u : Menu) (p : EH25.Opt.Point) (i : Nat) := pad u.d.letters (p.law i)
def data (u : Menu) (p : EH25.Opt.Point) (i : Nat → Nat) : Row := inputs u p ∘ i
def obs (u : Menu) (i : Nat → Nat) (j : Nat) : Observe :=
  if j = 0 then fun _ _ => none else fun r => u.d.prior (i r) j

variable {u : Menu} {p : EH25.Opt.Point} {i : Nat → Nat} {B : Rat}

theorem distrib (hp : u.Domain p) (hi : ∀ r ∈ rs, i r ∈ u.d.entries) :
    Distribution (alphabet u) rs (data u p i) := by
  refine ⟨?_,fun r _ => pad_total _ _⟩
  intro r hr
  obtain ⟨a,b⟩ := (u.admissible hp).2.2 _ (hi r hr)
  exact pad_nonneg _ _ a b

theorem expected (hu : u.Regular B) (hp : u.Domain p) (hi : ∀ r ∈ rs, i r ∈ u.d.entries)
    (r : Nat) (hr : r ∈ rs) (j : Nat) {n : Nat} (hn : 0 < n) :
    weighted (alphabet u) (data u p i r) (info (alphabet u) (data u p i) (obs u i j) n r)
      = u.d.suffixH (atom n) p j (i r) * norm n := by
  have h := distrib hp hi
  unfold Design.suffixH Design.finalH Design.priorH partitionH obs
  rw [identity_entropy _ _ hu.letters]
  split
  · rw [h.average_zero r hr hn]
    simp only [data,Function.comp_apply,inputs,alphabet]
    grind
  · exact Distribution.average (fun r => u.d.prior (i r) j) hu.letters r (hu.labels _ (hi r hr) j) hn

end EH26.Geo.Words
