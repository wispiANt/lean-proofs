module

public import EH26.GeoExpose

/-! Simultaneous preservation of all convex subsets, cups and caps. -/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane

def Chain (xs : List Pt) (d : Dir) :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, Left a b → Left b c → Sign d a b c

open Classical in
noncomputable def count (xs : List Pt) (d : Dir) :=
  ((subsets xs).filter (fun ys => decide (ys ≠ [] ∧ Chain ys d))).length

noncomputable def cost (xs : List Pt) := count xs .cup * count xs .cap

open Classical in
noncomputable def convexCount (xs : List Pt) :=
  ((subsets xs).filter (fun ys => decide (ys ≠ [] ∧ Extreme ys))).length

variable {xs : List Pt} {n : Nat}

theorem Stable.chain (s : Stable xs n) (d : Dir) :
    Chain xs d ↔ EH25.Geo.Cutting.Homogeneous (xs.map (sample n)) d := by
  constructor
  · intro h p hp q hq r hr pq qr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact (turn_iff pq qr d).mpr ((s.sign _ ha _ hb _ hc d).mp
      (h _ ha _ hb _ hc ((s.order _ ha _ hb).mpr pq) ((s.order _ hb _ hc).mpr qr)))
  · intro h a ha b hb c hc ab bc
    have pq := (s.order _ ha _ hb).mp ab
    have qr := (s.order _ hb _ hc).mp bc
    exact (s.sign _ ha _ hb _ hc d).mpr ((turn_iff pq qr d).mp
      (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem hc) pq qr))

theorem subsets_map {α β : Type} (f : α → β) (l : List α) :
    subsets (l.map f) = (subsets l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [subsets,ih,List.map_map,Function.comp_def]

theorem filtered_length {α β : Type} (l : List α) (f : α → β) (P : α → Bool) (Q : β → Bool)
    (eq : ∀ a ∈ l, P a = Q (f a)) : (l.filter P).length = ((l.map f).filter Q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have u := eq a List.mem_cons_self
    have v := ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))
    cases e : Q (f a) <;> simp [u,e,v]

theorem Stable.count_eq (s : Stable xs n) (d : Dir) :
    count xs d = Geo.count (xs.map (sample n)) d := by
  unfold count Geo.count Geo.chains
  rw [subsets_map]
  apply filtered_length
  intro ys hy
  have u := (s.sub (mem_subsets.mp hy)).chain d
  simp [u]

theorem convex_event (v : Valid xs) :
    Eventually fun n => convexCount xs = Geo.convexCount (xs.map (sample n)) := by
  have all : Eventually fun i => ∀ ys ∈ subsets xs,
      Extreme ys ↔ EH25.Geo.Cutting.Minimal (ys.map (sample i)) :=
    finite (subsets xs) fun _ h => extreme_event (v.sub (mem_subsets.mp h))
  apply all.mono
  intro i h
  unfold convexCount Geo.convexCount Geo.convex
  rw [subsets_map]
  apply filtered_length
  intro ys hy
  simp [h ys hy]

theorem realize (v : Valid xs) :
    Eventually fun n => Geo.Valid (xs.map (sample n)) ∧
      count xs .cup = Geo.count (xs.map (sample n)) .cup ∧
      count xs .cap = Geo.count (xs.map (sample n)) .cap ∧
      convexCount xs = Geo.convexCount (xs.map (sample n)) := by
  apply ((stable v).and (convex_event v)).mono
  rintro i ⟨s,c⟩
  exact ⟨s.valid v,s.count_eq _,s.count_eq _,c⟩

end EH26.Geo.RealPlane
