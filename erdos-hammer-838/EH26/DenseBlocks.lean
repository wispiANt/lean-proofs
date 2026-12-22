module

public import EH26.DenseClock

/-! Compute the flattened decision blocks with their actual signs
from the pruned tree and its left-to-right atom list. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo
open Registers Registers.Process Dense Geo.Words.Game.Marker
variable {X : Type} {k d Z S : Nat} {s : Source X k d} {w : s.Sample}
    (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)
    (clock : s.slots = List.range S)

include clock in
theorem pre_part (a : Nat) (ha : a ≤ S) :
    ∃ rest, s.questions w (s.mixed w) true = s.pre w a ++ rest := by
  rcases Nat.eq_or_lt_of_le ha with rfl|lt
  · refine ⟨[],?_⟩
    simp only [List.append_nil,questions,pre,times,earlier,clock,initial_range (Nat.le_refl _)]
  · obtain ⟨r,e⟩ := s.clock w (a:=a) (by rw [clock]; exact List.mem_range.mpr lt)
    exact ⟨_,by rw [e,List.append_assoc]⟩

include clock in
theorem monotone (a : Nat) (ha : a ≤ S) {u v : Nat} (uv : u ≤ v) (hv : v ≤ z.last i p t) :
    z.name i a t (z.rep i p t u) ≤ z.name i a t (z.rep i p t v) := by
  rcases Nat.eq_or_lt_of_le uv with rfl|lt
  · exact Nat.le_refl _
  obtain ⟨r,e⟩ := pre_part (w:=w) clock a ha
  have h : (z.leaves i t).Pairwise (Divides (s.pre w a ++ r)) := by
    rw [← e]
    exact ordered_leaves _ (z.generated i t)
  exact z.rep_pair i p t lt hv (name_order h)

include clock in
theorem finish {u v : Nat} (uv : u < v) (hv : v ≤ z.last i p t) :
    z.name i S t (z.rep i p t u) ≠ z.name i S t (z.rep i p t v) := by
  have e : s.pre w S = s.questions w (s.mixed w) true := by
    simp only [questions,pre,times,earlier,clock,initial_range (Nat.le_refl _)]
  intro h
  have a := (z.inlet i S t _ (z.rep_row i p t (show u ≤ z.last i p t by omega)) _
    (z.rep_row i p t hv)).mp h.symm
  have q := z.rep_pair i p t uv hv
    (show (z.leaves i t).Pairwise (Divides (s.questions w (s.mixed w) true)) from
      ordered_leaves _ (z.generated i t))
  rw [e] at a
  exact Dense.distinct q a

include clock in
theorem initial {u v : Nat} (uv : u < v) (hv : v ≤ z.last i p t) :
    z.name i 0 t (z.rep i p t u) = z.name i 0 t (z.rep i p t v) := by
  have q := z.rep_pair i p t uv hv
    (show (z.leaves i t).Pairwise (Divides (s.questions w (s.mixed w) true)) from
      ordered_leaves _ (z.generated i t))
  have e : s.pre w 0 = tests (s.fresh w).xs false (s.fresh w).gate := by
    simp [pre,earlier,clock,initial_range (Nat.zero_le S),Script.pre,Script.run]
  obtain ⟨r,h⟩ := pre_part (w:=w) clock 0 (Nat.zero_le _)
  rw [h,e] at q
  rcases divides_append q with b|⟨b,_⟩
  · exact False.elim (Bool.false_ne_true (Laws.ordered b).1)
  symm
  apply (z.inlet i 0 t _ (z.rep_row i p t (by omega)) _ (z.rep_row i p t hv)).mpr
  rw [e]
  exact b

include clock in
theorem refines_all {a b : Nat} (le : a ≤ b) (hb : b ≤ S)
    {x y : Grid X} (hx : x ∈ z.rows i t) (hy : y ∈ z.rows i t)
    (e : z.name i b t x = z.name i b t y) : z.name i a t x = z.name i a t y := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih (by omega) (z.refines clock i _ hb t x hx y hy e)

def sign (u v r : Nat) := decide (slope (z.spot i p t u) (z.spot i p t v) <
    slope (z.spot i p t v) (z.spot i p t r))

def blocks (G : Nat) (hz : 0 < Z) (hours : s.slots = List.range ((k-1)*Z)) :
    Blocks (schedule k Z hz) where
  last := z.last i p t
  bound := z.last_bound i p t
  block a j := z.name i a t (z.rep i p t j)
  small a _ j hj := z.small i a t _ (z.rep_row i p t hj)
  order a ha _ _ uv hv := z.monotone i p t hours a ha uv hv
  root u hu v hv := by
    rcases Nat.lt_trichotomy u v with h|rfl|h
    · exact z.initial i p t hours h hv
    · rfl
    · exact (z.initial i p t hours h hu).symm
  final u hu v hv e := by
    rcases Nat.lt_trichotomy u v with h|rfl|h
    · exact False.elim (z.finish i p t hours h hv e)
    · rfl
    · exact False.elim (z.finish i p t hours h hu e.symm)
  refines _ _ le hb _ hx _ hy := z.refines_all i t hours le hb
    (z.rep_row i p t hx) (z.rep_row i p t hy)
  sign := z.sign i p t
  group := Param.group s.F.q G (z.band i t)

end EH26.Laws.Source.Cohort
