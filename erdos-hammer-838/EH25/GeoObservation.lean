module

public import EH25.GeoMarkers

/-!
One observation function for all labels, the size of its alphabet,
and the union bound against a frozen exterior list of lines. Apply
with the heavy labels added to the remainder and encoded by none.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Core
open Erdos838.Extraction.Plane

open Classical in
noncomputable def observe (a : List Point → Assignment) :
    List (List Point) → Point → Option Marker
  | [], _ => none
  | ys::ps, x => if x ∈ ys then some ((a ys).pick x) else observe a ps x

theorem read (a : List Point → Assignment) (ps : List (List Point)) (nd : ps.flatten.Nodup)
    (ys : List Point) (hy : ys ∈ ps) (x : Point) (hx : x ∈ ys) :
    observe a ps x = some ((a ys).pick x) := by
  induction ps with
  | nil => contradiction
  | cons zs ps ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rw [observe]
    rcases List.mem_cons.mp hy with rfl|h
    · rw [if_pos hx]
    · have neg : x ∉ zs := fun m => nd.2.2 x m x (List.mem_flatten.mpr ⟨ys,h,hx⟩) rfl
      rw [if_neg neg]
      exact ih nd.2.1 h

theorem exception (a : List Point → Assignment) (ps : List (List Point))
    (x : Point) (out : x ∉ ps.flatten) : observe a ps x = none := by
  induction ps with
  | nil => rfl
  | cons ys ps ih =>
    rw [List.flatten_cons,List.mem_append,not_or] at out
    rw [observe,if_neg out.1,ih out.2]

def book (a : List Point → Assignment) (ps : List (List Point)) :=
  none :: (ps.flatMap fun ys => (a ys).pool.map some)

theorem book_size (a : List Point → Assignment) (ps : List (List Point)) (H : Nat)
    (valid : ∀ ys ∈ ps, (a ys).Valid ys H) :
    (book a ps).length ≤ ps.length*(H*H)+1 := by
  unfold book
  rw [List.length_cons]
  apply Nat.succ_le_succ
  induction ps with
  | nil => simp
  | cons ys ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
      Nat.add_comm (ps.length*(H*H))]
    exact Nat.add_le_add (valid ys (by simp)).1 (ih fun zs hz => valid zs (by simp [hz]))

theorem book_covers (a : List Point → Assignment) (ps : List (List Point)) (H : Nat)
    (valid : ∀ ys ∈ ps, (a ys).Valid ys H) (nd : ps.flatten.Nodup) (x : Point) :
    observe a ps x ∈ book a ps := by
  by_cases q : x ∈ ps.flatten
  · obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp q
    rw [read a ps nd ys hy x hx]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ys,hy,
      List.mem_map.mpr ⟨_,((valid ys hy).2.2 x hx).1,rfl⟩⟩)
  · rw [exception a ps x q]
    exact List.mem_cons_self

theorem dedup {X : Type} (xs : List X) :
    ∃ ys : List X, ys.Sublist xs ∧ ys.Nodup ∧ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => exact ⟨[],.slnil,.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,s,n,c⟩ := ih
    by_cases e : x ∈ ys
    · exact ⟨ys,.cons _ s,n,by grind⟩
    · exact ⟨x::ys,.cons_cons _ s,List.nodup_cons.mpr ⟨e,n⟩,by grind⟩

def touches (o : Option Marker) (f : Line) : Prop :=
  match o with
  | none => False
  | some m => ∃ z, m.region z ∧ f.val z = 0

open Classical in
noncomputable def event (o : Point → Option Marker) (μ : Point → Rat) (f : Line) (x : Point) :=
  if touches (o x) f then μ x else 0

theorem event_eq (a : List Point → Assignment) (ps : List (List Point))
    (xs zs : List Point) (perm : xs.Perm (ps.flatten++zs)) (nd : xs.Nodup)
    (μ : Point → Rat) (f : Line) :
    total xs (event (observe a ps) μ f) =
      total ps (fun ys => total ys (observedCharge (a ys) μ f)) := by
  classical
  obtain ⟨d,_,apart⟩ := List.nodup_append.mp (perm.nodup_iff.mp nd)
  have z : total zs (event (observe a ps) μ f) = 0 := by
    have e : total zs (event (observe a ps) μ f) = total zs (fun _ => 0) := by
      apply total_eq
      intro x hx
      unfold event
      rw [exception a ps x (fun q => apart x q x hx rfl)]
      simp [touches]
    rw [e,total_const,Rat.mul_zero]
  rw [total_perm _ perm,total_append,z,Rat.add_zero]
  have flat (qs : List (List Point)) (g : Point → Rat) :
      total qs.flatten g = total qs (fun ys => total ys g) := by
    induction qs with
    | nil => rfl
    | cons ys qs ih => rw [List.flatten_cons,total_append,ih,total]
  rw [flat]
  apply total_eq
  intro ys hy
  apply total_eq
  intro x hx
  unfold event observedCharge
  rw [read a ps d ys hy x hx]
  simp [touches]
  rfl

open Classical in
noncomputable def bad (o : Point → Option Marker) (ν : Point → Rat) (fs : List Line) (x : Point) :=
  if ∃ f ∈ fs, touches (o x) f then ν x else 0

/-- Change of density for a conditional posterior and a union bound.
The line list is fixed before this observation. -/
theorem frozen (a : List Point → Assignment) (ps : List (List Point))
    (xs zs : List Point) (perm : xs.Perm (ps.flatten++zs)) (nd : xs.Nodup)
    (μ ν : Point → Rat) (fs : List Line) (L C : Rat) (p : 0 ≤ L)
    (base : ∀ x ∈ xs, 0 ≤ μ x) (density : ∀ x ∈ xs, ν x ≤ L*μ x)
    (bound : ∀ f ∈ fs, total ps (fun ys => total ys (observedCharge (a ys) μ f)) ≤ C) :
    total xs (bad (observe a ps) ν fs) ≤ L*((fs.length:Rat)*C) := by
  classical
  let o := observe a ps
  have one (x : Point) (hx : x ∈ xs) :
      bad o ν fs x ≤ L*total fs (fun f => event o μ f x) := by
    have nn (f : Line) (_ : f ∈ fs) : 0 ≤ event o μ f x := by
      unfold event
      split
      · exact base x hx
      · exact Rat.le_refl
    unfold bad
    split
    · rename_i e
      obtain ⟨f,hf,h⟩ := e
      have v := item_le nn hf
      have eq : event o μ f x = μ x := if_pos h
      rw [eq] at v
      exact Rat.le_trans (density x hx) (Rat.mul_le_mul_of_nonneg_left v p)
    · exact Rat.mul_nonneg p (total_nonneg _ _ nn)
  have z := total_le xs _ _ one
  rw [total_mul,total_swap xs fs (fun x f => event o μ f x)] at z
  refine Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left (total_mono_bound fs _ C ?_) p)
  intro f hf
  exact Rat.le_trans (by rw [event_eq a ps xs zs perm nd μ f];exact Rat.le_refl) (bound f hf)

end EH25.Geo.Cutting
