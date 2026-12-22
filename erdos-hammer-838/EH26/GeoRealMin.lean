module

public import EH26.GeoRealCount

/-!
The two minima coincide with the rational versions for every n, not
merely at the level of asymptotic tests.
-/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane

private theorem det_any {xs : List Point} (v : Geo.Valid xs)
    {a b c : Point} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : det a b c ≠ 0 := by
  have ordered (p q r : Point) (mp : p ∈ xs) (mq : q ∈ xs) (mr : r ∈ xs)
      (pq : p.x < q.x) (qr : q.x < r.x) : det p q r ≠ 0 := by
    have w := v.general _ mp _ mq _ mr pq qr
    rcases (show slope p q < slope q r ∨ slope p q = slope q r ∨ slope q r < slope p q by grind) with l|l|l
    · exact Rat.ne_of_gt ((turn_iff pq qr .cup).mp l)
    · contradiction
    · have := (turn_iff pq qr .cap).mp l
      unfold signed at this
      grind
  rcases v.order.compare ha hb ab with x|x <;>
    rcases v.order.compare hb hc bc with y|y <;>
    rcases v.order.compare ha hc ac with z|z
  · exact ordered _ _ _ ha hb hc x y
  · grind
  · have := ordered _ _ _ ha hc hb z y
    unfold det at *
    grind
  · have := ordered _ _ _ hc ha hb z x
    unfold det at *
    grind
  · have := ordered _ _ _ hb ha hc x z
    unfold det at *
    grind
  · have := ordered _ _ _ hb hc ha y z
    unfold det at *
    grind
  · grind
  · have := ordered _ _ _ hc hb ha y x
    unfold det at *
    grind

theorem embed_valid {xs : List Point} (v : Geo.Valid xs) : Valid (xs.map embed) := by
  constructor
  · unfold Ordered
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ v.order
    intro p q pq
    exact (pos_const (q.x-p.x)).mpr (by grind)
  · intro a ha b hb c hc ab bc ac
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have w := det_any v hp hq hr (fun e => ab (congrArg embed e))
      (fun e => bc (congrArg embed e)) (fun e => ac (congrArg embed e))
    rcases (show 0 < det p q r ∨ 0 = det p q r ∨ det p q r < 0 by grind) with l|l|l
    · exact .inl ((pos_const _).mpr l)
    · exact False.elim (w l.symm)
    · exact .inr ((pos_const (-det p q r)).mpr (by grind))

theorem roundtrip (xs : List Point) (n : Nat) : (xs.map embed).map (sample n) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,sample,embed] at *

theorem embed_counts {xs : List Point} (v : Geo.Valid xs) :
    cost (xs.map embed) = Geo.cost xs ∧ convexCount (xs.map embed) = Geo.convexCount xs := by
  obtain ⟨n,_,a,b,c⟩ := (realize (embed_valid v)).some
  rw [roundtrip] at a b c
  rw [cost,Geo.cost,a,b,c]
  exact ⟨rfl,rfl⟩

def RealizedF (n k : Nat) := ∃ xs, Valid xs ∧ xs.length = n ∧ convexCount xs = k

open Classical in
noncomputable def f (n : Nat) :=
  if h : ∃ k, RealizedF n k ∧ ∀ j, RealizedF n j → k ≤ j then h.choose else 0

theorem realizedF (n k : Nat) : RealizedF n k ↔ Geo.RealizedF n k := by
  constructor
  · rintro ⟨xs,v,e,c⟩
    obtain ⟨i,h,_,_,u⟩ := (realize v).some
    exact ⟨_,h,by simp [e],u.symm.trans c⟩
  · rintro ⟨xs,v,e,c⟩
    exact ⟨_,embed_valid v,by simp [e],(embed_counts v).2.trans c⟩

theorem f_eq (n : Nat) : f n = Geo.f n := by
  have eq : RealizedF = Geo.RealizedF := funext fun i => funext fun k => propext (realizedF i k)
  unfold f Geo.f
  rw [eq]

end EH26.Geo.RealPlane
