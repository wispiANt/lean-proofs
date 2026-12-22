module

public import EH26.GeoSeparate

/-! Sorting the sheared configuration preserves its convex count. -/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane EH25.Geo.Cutting

variable {xs ys : List Pt} {p : Pt}

private def selected {α : Type} (l : List α) (f : List α → Bool) :=
  ((subsets l).filter f).length

private theorem selected_cons {α : Type} (a : α) (l : List α) (f : List α → Bool) :
    selected (a::l) f = selected l f + selected l (fun t => f (a::t)) := by
  unfold selected
  rw [subsets,List.filter_append,List.length_append]
  exact congrArg (_ + ·) (filtered_length _ _ _ _ (by intros; rfl)).symm

private theorem selected_perm {α : Type} {l r : List α} (p : l.Perm r)
    (f : List α → Bool) (h : ∀ a b, a.Perm b → f a = f b) : selected l f = selected r f := by
  induction p generalizing f with
  | nil => rfl
  | cons x t ih =>
    rw [selected_cons,selected_cons,ih f h,ih _ (fun _ _ u => h _ _ (u.cons x))]
  | swap x y l =>
    simp only [selected_cons]
    have e : (fun t => f (y::x::t)) = (fun t => f (x::y::t)) :=
      funext fun t => h _ _ (.swap x y t)
    rw [e]
    omega
  | trans _ _ u v => exact (u f h).trans (v f h)

theorem InHull.weaken (h : InHull xs p) (s : xs ⊆ ys) : InHull ys p := by
  intro ε he
  apply (h ε he).mono
  rintro i ⟨q,hq,near⟩
  refine ⟨q,flatten_hull ?_ hq,near⟩
  rintro a ⟨ha,ne⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact .vertex ⟨List.mem_map_of_mem (s hx),ne⟩

theorem perm_count (p : xs.Perm ys) : convexCount xs = convexCount ys := by
  unfold convexCount
  apply selected_perm p
  intro a b q
  have e : a ≠ [] ↔ b ≠ [] := by
    constructor
    · exact fun h g => h ((g ▸ q : a.Perm []).eq_nil)
    · exact fun h g => h ((g ▸ q.symm : b.Perm []).eq_nil)
  have t : Extreme a ↔ Extreme b :=
    ⟨fun h x hx u => h x (q.symm.subset hx) (u.weaken q.symm.subset),
     fun h x hx u => h x (q.subset hx) (u.weaken q.subset)⟩
  simp [e,t]

theorem sample_order (s : Separate xs) :
    Eventually fun i => ∀ p ∈ xs, ∀ q ∈ xs, p ≠ q →
      (sample i p).x ≤ (sample i q).x → Left p q := by
  apply finite xs
  intro p hp
  apply finite xs
  intro q hq
  by_cases e : p = q
  · exact ⟨0,by simp [e]⟩
  rcases s p hp q hq e with l|l
  · exact ⟨0,fun _ _ _ _ => l⟩
  · exact (Pos.strict l).mono fun _ t _ _ => by grind

theorem sorted (s : Separate xs) (nd : xs.Nodup) : ∃ ys, ys.Perm xs ∧ Ordered ys := by
  obtain ⟨i,t⟩ := (sample_order s).some
  let le := fun a b => decide ((sample i a).x ≤ (sample i b).x)
  have trans : ∀ a b c, le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Rat.le_trans
  have total : ∀ a b, le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Rat.le_total
  have p := List.mergeSort_perm xs le
  have o := List.pairwise_mergeSort trans total xs
  refine ⟨_,p,?_⟩
  have n : (xs.mergeSort le).Pairwise (· ≠ ·) := p.symm.nodup nd
  exact List.Pairwise.imp_of_mem (fun ha hb h =>
    t _ (p.subset ha) _ (p.subset hb) h.1 (of_decide_eq_true h.2))
    (List.pairwise_and_iff.mpr ⟨n,o⟩)

theorem normalize (v : Raw xs) :
    ∃ ys, Valid ys ∧ ys.length = xs.length ∧ convexCount ys = convexCount xs := by
  obtain ⟨u,sep⟩ := v.separate
  have inj (a b : Pt) (e : shear u a = shear u b) : a = b := by
    simpa only [undo] using congrArg (shear u.reverse) e
  obtain ⟨ys,p,o⟩ := sorted sep (map_nd inj v.nd)
  refine ⟨ys,⟨o,?_⟩,p.length_eq.trans (List.length_map ..),
    (perm_count p).trans (shear_count _ u)⟩
  intro a ha b hb c hc ab bc ac
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (p.subset ha)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset hb)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (p.subset hc)
  rw [shear_sign,shear_sign]
  exact v.general _ hi _ hj _ hk (fun e => ab (congrArg (shear u) e))
    (fun e => bc (congrArg (shear u) e)) (fun e => ac (congrArg (shear u) e))

end EH26.Geo.RealPlane
