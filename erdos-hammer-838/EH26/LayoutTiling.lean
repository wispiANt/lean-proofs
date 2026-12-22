module

public import EH26.LayoutWindows

/-! Endpoint equalities and an exact partition for a finitely supported law. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

theorem tile_congr {X Y : Type} {lo hi : X → R} {l h : Y → R} {a b : R}
    {xs : List X} (f : X → Y) (e : Tiles lo hi xs a b)
    (u : ∀ x ∈ xs, l (f x) = lo x) (v : ∀ x ∈ xs, h (f x) = hi x) :
    Tiles l h (xs.map f) a b := by
  induction xs generalizing a with
  | nil => exact e
  | cons x xs ih =>
    obtain ⟨q,r⟩ := e
    rw [List.map_cons,Tiles,u x List.mem_cons_self,v x List.mem_cons_self]
    exact ⟨q,ih r (fun _ m => u _ (List.mem_cons_of_mem _ m))
      (fun _ m => v _ (List.mem_cons_of_mem _ m))⟩

theorem partition (ids : List Nat) (nd : ids.Nodup) (q : Nat → R) (x : R) :
    ∃ l h : Nat → R, Tiles l h ids x (x + sumR ids q) ∧
      ∀ i ∈ ids, h i - l i = q i := by
  induction ids generalizing x with
  | nil =>
    refine ⟨fun _ => 0,fun _ => 0,?_,by simp⟩
    rw [Tiles,snil]
    grind
  | cons i ids ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    obtain ⟨l,h,t,u⟩ := ih n (x + q i)
    let L := fun j => if j = i then x else l j
    let H := fun j => if j = i then x + q i else h j
    have ne (j) (m : j ∈ ids) : j ≠ i := fun e => no (e ▸ m)
    refine ⟨L,H,?_,?_⟩
    · have a := tile_congr (l:=L) (h:=H) id t
        (fun j m => if_neg (ne _ m)) (fun j m => if_neg (ne _ m))
      rw [List.map_id] at a
      rw [Tiles,scons,show L i = x from if_pos rfl,show H i = x + q i from if_pos rfl,
        show x + (q i + sumR ids q) = x + q i + sumR ids q by grind]
      exact ⟨rfl,a⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · simp only [H,L,if_true]
        grind
      simp only [H,L,if_neg (ne j m),u _ m]

variable {xs ys : List Point} {r : Point → Point → Prop}

/-- At any visited label, the right endpoint meets either one or the next start.
Consequently a label with all the same successors cannot end any later. -/
theorem right_le (W : Windows xs r) {x y : Point} (hy : y ∈ xs)
    (u : ∀ z ∈ xs, r x z → r y z) (s : ys ⊆ xs) (o : ys.Pairwise r)
    {a} (e : Tiles W.l W.h ys a 1) (hx : x ∈ ys) : W.h y ≤ W.h x := by
  induction ys generalizing a with
  | nil => contradiction
  | cons z ys ih =>
    obtain ⟨_,t⟩ := e
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    have sy : ys ⊆ xs := fun _ m => s (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp hx with rfl|m
    · cases ys with
      | nil =>
        rw [Tiles] at t
        rw [t]
        exact W.upper y hy
      | cons w ws =>
        have h := sy (a:=w) List.mem_cons_self
        rw [Tiles] at t
        rw [t.1]
        exact W.apart _ hy _ h (u _ h (first _ List.mem_cons_self))
    exact ih sy tail t m

theorem tile_sum {X : Type} {lo hi : X → R} {a b : R} {l : List X}
    (e : Tiles lo hi l a b) : sumR l (fun x => hi x - lo x) = b - a := by
  induction l generalizing a with
  | nil => rw [Tiles] at e; rw [snil,e]; grind
  | cons x l ih =>
    obtain ⟨rfl,t⟩ := e
    rw [scons,ih t]
    grind

end EH26.Slack.Construction
