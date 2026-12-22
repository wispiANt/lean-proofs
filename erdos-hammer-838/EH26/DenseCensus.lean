module

public import EH26.DenseOrder

/-! Filter the actual atom list by the surviving census. Repetition in
the census contributes mass, but never extra decision letters. When
everything was erased the one dummy row is handled the same way. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo
open Registers Registers.Process Dense
variable {X : Type} {k d S : Nat} {s : Source X k d} {w : s.Sample}
  (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)

def sample := reported p (z.tree i t) (z.rows i t)

theorem sample_sub : z.sample i p t ⊆ z.rows i t := (report_sub ..).subset

theorem sample_pos : 0 < (z.sample i p t).length := report_pos (z.counted i t) p

open Classical in
def reps := (z.leaves i t).filter fun x => decide (x ∈ z.sample i p t)

theorem rep_sub : (z.reps i p t).Sublist (z.leaves i t) := List.filter_sublist

theorem represented {x : Grid X} : x ∈ z.reps i p t ↔ x ∈ z.sample i p t := by
  classical
  rw [reps,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨z.included i t (z.sample_sub i p t h),h⟩⟩

def last := (z.reps i p t).length - 1

theorem rep_len : (z.reps i p t).length = z.last i p t + 1 := by
  have u : 0 < (z.reps i p t).length :=
    List.length_pos_of_mem ((z.represented i p t).mpr (List.getElem_mem (z.sample_pos i p t)))
  unfold last
  omega

theorem last_bound : z.last i p t < EH25.Opt.cap k := by
  have h := (z.rep_sub i p t).length_le
  rw [z.rep_len,leaves,List.length_map] at h
  exact Nat.le_trans h (s.few w _ _ _ (z.generated i t))

def rep (j : Nat) : Grid X := (z.reps i p t).getD j (z.first i t)

theorem rep_get {j : Nat} (hj : j ≤ z.last i p t) :
    z.rep i p t j = (z.reps i p t)[j]'(by rw [z.rep_len]; omega) := by
  have h : j < (z.reps i p t).length := by rw [z.rep_len]; omega
  simp [rep,List.getD,List.getElem?_eq_getElem h]

theorem rep_mem {j : Nat} (hj : j ≤ z.last i p t) : z.rep i p t j ∈ z.sample i p t := by
  rw [z.rep_get i p t hj,← z.represented]
  exact List.getElem_mem ..

theorem rep_row {j : Nat} (hj : j ≤ z.last i p t) : z.rep i p t j ∈ z.rows i t :=
  z.sample_sub i p t (z.rep_mem i p t hj)

theorem rep_occurs {j : Nat} (hj : j ≤ z.last i p t) :
    Occurs (z.tree i t) (z.rep i p t j) := z.occurs i (z.rep_row i p t hj)

theorem rep_pair {a b : Nat} (lt : a < b) (hb : b ≤ z.last i p t)
    {R : Grid X → Grid X → Prop} (ok : (z.leaves i t).Pairwise R) :
    R (z.rep i p t a) (z.rep i p t b) := by
  rw [z.rep_get i p t (show a ≤ z.last i p t by omega),z.rep_get i p t hb]
  exact List.pairwise_iff_getElem.mp (ok.sublist (z.rep_sub i p t)) _ _ _ _ lt

def spot (j : Nat) := s.label (z.rep i p t j).1.1

theorem location {j : Nat} (hj : j ≤ z.last i p t) : z.spot i p t j ∈ s.F.pts :=
  s.legal _ (w.support _ ((s.mixed w).valid _
    (support (z.generated i t) (z.rep_occurs i p t hj))).1).1

theorem horizontal {a b : Nat} (lt : a < b) (hb : b ≤ z.last i p t) :
    (z.spot i p t a).x < (z.spot i p t b).x ∧
    s.F.edge (z.spot i p t a) (z.spot i p t b) = z.band i t := by
  have m : (z.leaves i t).Pairwise
      (Across s.F (fun y => s.label y.1.1) Prod.snd) :=
    List.pairwise_map.mpr (tagged (s.splits w (s.mixed w) true) (z.generated i t))
  have u := z.rep_pair i p t lt hb m
  exact ⟨u.1,u.2.2.trans (z.common i t _ (z.rep_occurs i p t (by omega)))⟩

theorem complete {x : Grid X} (hx : x ∈ z.sample i p t) :
    ∃ j ≤ z.last i p t, z.rep i p t j = x := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((z.represented i p t).mpr hx)
  have le : j ≤ z.last i p t := by rw [z.rep_len] at hj; omega
  exact ⟨j,le,(z.rep_get i p t le).trans e⟩

end EH26.Laws.Source.Cohort
