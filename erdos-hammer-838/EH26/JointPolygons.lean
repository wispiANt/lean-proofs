module

public import EH26.GeoShearMin

/-! The convention in Geometry that counts only convex polygons
with at least three vertices. Small subsets are counted exactly, even
before minimizing over the raw real configurations. -/

@[expose] public section
namespace EH26.Joint
open EH26.Geo.RealPlane
open EH26.Geo (subsets mem_subsets)

private def axis (x y : Rat) : Direction :=
  ⟨fun _ => x,fun _ => y,Cauchy.const _,Cauchy.const _⟩

private theorem along {p q : Pt} (h : Apart p q) :
    ∃ v : Direction, Pos fun n => v.eval p n (sample n q) := by
  rcases h with x|x|x|x
  · exact ⟨axis 1 0,by simpa [axis,Direction.eval, Rat.add_zero, Rat.zero_add] using! x⟩
  · refine ⟨axis (-1) 0,?_⟩
    have e : (fun n => (axis (-1) 0).eval p n (sample n q)) =
        (fun n => (sample n p).x - (sample n q).x) := by
      funext n; unfold Direction.eval axis; dsimp; grind
    rw [e]
    exact x
  · exact ⟨axis 0 1,by simpa [axis,Direction.eval, Rat.add_zero, Rat.zero_add] using! x⟩
  · refine ⟨axis 0 (-1),?_⟩
    have e : (fun n => (axis 0 (-1)).eval p n (sample n q)) =
        (fun n => (sample n p).y - (sample n q).y) := by
      funext n; unfold Direction.eval axis; dsimp; grind
    rw [e]
    exact x

private theorem short {xs ys : List Pt} (h : Raw xs) (sub : ys.Sublist xs)
    (l : ys.length < 3) : Extreme ys := by
  intro p hp
  by_cases a : ∃ q ∈ ys, q ≠ p
  · obtain ⟨q,hq,ne⟩ := a
    obtain ⟨v,x⟩ := along (h.apart p (sub.subset hp) q (sub.subset hq) ne.symm)
    apply Exposes.outside (v:=v)
    intro r hr e
    have : r = q := by
      match ys with
      | [] | [_] | [_,_] => simp at hp hq hr <;> grind
      | _::_::_::_ => simp at l; omega
    exact this.symm ▸ x
  apply Exposes.outside (v:=axis 0 0)
  exact fun q hq ne => False.elim (a ⟨q,hq,ne⟩)

def discarded : Nat → Nat
  | 0 => 0
  | n+1 => discarded n + (n+1)

theorem discarded_eq (n : Nat) : 2*discarded n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [discarded]; grind

private def count {α : Type} (l : List α) (f : List α → Bool) :=
  ((subsets l).filter f).length

private theorem count_cons {α : Type} (a : α) (l : List α) (f : List α → Bool) :
    count (a::l) f = count l f + count l (fun t => f (a::t)) := by
  unfold count
  rw [subsets,List.filter_append,List.length_append]
  exact congrArg (_ + ·) (filtered_length _ _ _ _ (by intros; rfl)).symm

private theorem number {α : Type} (l : List α) :
    count l (fun t => decide (t.length = 0)) = 1 ∧
    count l (fun t => decide (t.length < 2)) = l.length+1 ∧
    count l (fun t => decide (0 < t.length ∧ t.length < 3)) = discarded l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a l ih =>
    have e : count l (fun _ => false) = 0 := by simp [count]
    have u : (fun t : List α => decide ((a::t).length < 2)) =
        (fun t => decide (t.length = 0)) := by funext t; simp only [List.length_cons,decide_eq_decide]; omega
    have v : (fun t : List α => decide (0 < (a::t).length ∧ (a::t).length < 3)) =
        (fun t => decide (t.length < 2)) := by funext t; simp only [List.length_cons,decide_eq_decide]; omega
    have w : (fun t : List α => decide ((a::t).length = 0)) =
        (fun _ => false) := by funext; simp
    simp only [count_cons]
    rw [u,v,w,e,ih.1,ih.2.1,ih.2.2,List.length_cons,discarded]
    omega

open Classical in
noncomputable def polygons (xs : List Pt) :=
  ((subsets xs).filter fun ys => decide (3 ≤ ys.length ∧ Extreme ys)).length

theorem partition {xs : List Pt} (h : Raw xs) :
    convexCount xs = polygons xs + discarded xs.length := by
  classical
  let f := fun t : List Pt => decide (t ≠ [] ∧ Extreme t)
  let g := fun t : List Pt => decide (3 ≤ t.length ∧ Extreme t)
  let s := fun t : List Pt => decide (0 < t.length ∧ t.length < 3)
  have aux (l : List (List Pt)) (sub : l ⊆ subsets xs) :
      (l.filter f).length = (l.filter g).length + (l.filter s).length := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      have e := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      have eq : y ≠ [] ↔ 0 < y.length := List.length_pos_iff.symm
      have x : y.length < 3 → Extreme y := short h (mem_subsets.mp (sub List.mem_cons_self))
      simp only [List.filter_cons]
      split <;> split <;> split <;> simp_all only [f,g,s,decide_eq_true_eq,List.length_cons] <;> grind
  exact (aux (subsets xs) (fun _ h => h)).trans (congrArg (_ + ·) (number xs).2.2)

noncomputable def polygonMin (n : Nat) := rawF n - discarded n

theorem minimum (n : Nat) :
    (∃ xs, Raw xs ∧ xs.length = n ∧ polygons xs = polygonMin n) ∧
    (∀ xs, Raw xs → xs.length = n → polygonMin n ≤ polygons xs) ∧
    rawF n = polygonMin n + discarded n := by
  obtain ⟨⟨xs,v,l,m⟩,b⟩ := rawF_spec n
  rw [partition v,l] at m
  unfold polygonMin
  refine ⟨⟨xs,v,l,by omega⟩,?_,by omega⟩
  intro ys w t
  have q := b _ w t
  rw [partition w,t] at q
  omega

end EH26.Joint
