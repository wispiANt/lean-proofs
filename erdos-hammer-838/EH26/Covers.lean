module

public import EH26.GeoLists

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry

theorem pair_iff {α β} {xs : List α} {ys : List β} {a b} :
    (a,b) ∈ pairs Prod.mk xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [pairs]

theorem pair_nd {α β} {xs : List α} {ys : List β} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs Prod.mk xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp a
    rw [show pairs Prod.mk (x::xs) ys =
      ys.map (Prod.mk x) ++ pairs Prod.mk xs ys by rfl,List.nodup_append]
    refine ⟨map_nd (fun u v e => (Prod.mk.inj e).2) b,ih h,?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact m (pair_iff.mp hb).1

theorem union_bound {α β} (f : α → List β) {xs : List α} {M : Nat}
    (b : ∀ a ∈ xs, (f a).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have w := ih (fun x hx => b x (by simp [hx]))
    have q := b a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

open Classical
noncomputable def keep (p : Point → Prop) (xs : List Point) :=
  xs.filter (fun x => decide (p x))

theorem keep_all {A : List Point} {p : Point → Prop} (a : ∀ x ∈ A, p x) :
    keep p A = A := List.filter_eq_self.mpr (fun x h => decide_eq_true (a x h))

theorem keep_none {A : List Point} {p : Point → Prop} (a : ∀ x ∈ A, ¬p x) :
    keep p A = [] := List.filter_eq_nil_iff.mpr (fun x h e => a x h (of_decide_eq_true e))

theorem keep_join (A B : List Point) (p : Point → Prop) :
    keep p (A++B) = keep p A ++ keep p B := List.filter_append A B

end EH26.Splice
