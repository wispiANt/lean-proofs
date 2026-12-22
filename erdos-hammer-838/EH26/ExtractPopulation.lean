module

public import EH25.GeoSample
public import EH26.ExtractAnswer
public import EH26.MarkerRetained

/-! Sampling a first-register class. Trees discarded or collapsed to a
singleton have zero observations and are omitted from the game. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt Geo.Words.Game.Marker

private theorem run_bound {k : Nat} (hk : 8 ≤ k) (es : List (List Nat))
    (len : ∀ e ∈ es, (e.length:Rat) ≤ cap k)
    (lt : ∀ e ∈ es, ∀ j ∈ e, j < k) :
    longest (price k) es ≤ cap k := by
  induction es with
  | nil => exact Rat.natCast_nonneg
  | cons e es ih =>
    have a := total_le e (price k) (fun _ => 1) (by
      intro j hj
      have z := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (lt _ (by simp) j hj)))
        (Rat.le_of_lt (unit_bounds hk).1)
      have q : unit k * k = 1 :=
        Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
      unfold price; grind)
    rw [total_const,Rat.mul_one] at a
    have b := len e (by simp)
    have c := ih (fun _ h => len _ (by simp [h])) (fun _ h => lt _ (by simp [h]))
    change (if total e (price k) ≤ longest (price k) es then longest (price k) es
      else total e (price k)) ≤ cap k
    split <;> grind

theorem tariff_bound {k : Nat} (hk : 8 ≤ k) {r : Row} (h : r.Valid k) :
    tariff k r ≤ 2*(cap k : Rat) := by
  obtain ⟨u,v⟩ := r.code.bounded h.legal.1
  have a := run_bound hk _ u (fun e he j hj => (r.code.charged_stages h.legal true e he j hj).2)
  have b := run_bound hk _ v (fun e he j hj => (r.code.charged_stages h.legal false e he j hj).2)
  unfold tariff Chains.cost
  grind

/-- A first-register class, with natural labels for histories, branches,
slots and groups. Every restricted experiment uses the same first datum. -/
structure Population (k : Nat) where
  T : Type
  X : Type
  D : Type
  c : EH25.Geo.Class T X Nat Nat Nat Nat
  C : Calendar
  S : System D
  d : D
  keep : T → Bool
  copy : T → Copy
  law : T → Nat → Rat
  valid : ∀ t, keep t → Row.Valid k ⟨(copy t).code,law t⟩
  retained : ∀ t, keep t → ∃ P, Retained k C S d (copy t) P
  group : ∀ t, keep t → (copy t).group = c.group t
  slots : ∀ t, keep t → ∀ s, (copy t).Uses C s → s ∈ c.slots t
  scale : Rat
  nonneg : 0 ≤ scale
  small : scale ≤ 1

namespace Population
variable {k : Nat} (P : Population k)

def row (t : P.T) : Row := ⟨(P.copy t).code,P.law t⟩
def rows (ts : List P.T) := (ts.filter P.keep).map P.row
def mask (f : Row → Rat) (t : P.T) := if P.keep t then f (P.row t) else 0
def expected (f : Row → Rat) := P.scale * P.c.law.mean (P.mask f)

theorem rows_valid (ts : List P.T) : ∀ r ∈ P.rows ts, r.Valid k := by
  intro r hr
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp hr
  exact P.valid _ (List.mem_filter.mp h).2

theorem game {ts : List P.T} (h : ts.Pairwise P.c.Apart) :
    Available k ((P.rows ts).map Row.code) := by
  let xs := (ts.filter P.keep).map P.copy
  have good : xs.Pairwise (Compatible P.C) := by
    apply List.pairwise_map.mpr
    apply (h.filter P.keep).imp_of_mem
    intro t u ht hu e
    have kt := (List.mem_filter.mp ht).2
    have ku := (List.mem_filter.mp hu).2
    exact ⟨by rw [P.group _ kt,P.group _ ku]; exact e.1,
      fun s a b => e.2 s (P.slots _ kt _ a) (P.slots _ ku _ b)⟩
  have ok : Common k (xs.map Copy.code) := by
    apply common good (d:=P.d) (S:=P.S)
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact P.retained _ (List.mem_filter.mp ht).2
  unfold xs at ok
  rw [List.map_map] at ok
  rw [rows,List.map_map]
  exact ok.win

theorem rows_total (ts : List P.T) (f : Row → Rat) :
    total (P.rows ts) f = total ts (P.mask f) := by
  unfold rows
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons,total]
    split
    · next h => rw [List.map_cons,total,ih,mask,if_pos h]
    · next h => rw [ih,mask,if_neg h,Rat.zero_add]

def measure (m j : Nat) := if j = k then tariff k else stat k m j

theorem bounds (hk : 8 ≤ k) {m : Nat} (hm : 0 < m) (j : Nat) (t : P.T) :
    0 ≤ P.mask (measure (k:=k) m j) t ∧ P.mask (measure (k:=k) m j) t ≤ 2*(cap k:Rat) := by
  unfold mask
  split
  · next h =>
    have valid : (P.row t).Valid k := P.valid t h
    unfold measure
    split
    · exact ⟨tariff_nonneg ..,tariff_bound hk valid⟩
    · exact stat_bounds valid hm j
  · exact ⟨Rat.le_refl,Rat.mul_nonneg (by decide) Rat.natCast_nonneg⟩

end Population
end EH26.Extract
