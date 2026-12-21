module

public import BM.FrameSolve

@[expose] public section

/-! Moving a cut between exterior rows. The extra left anchor makes
triangular interpolation square, including at rank one. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {ws : List (Lift.Word a.dim)} {l r : List Index} {n : Nat}

theorem split_left (inc : Increasing l) {i : Nat} (b : i < l.length) :
    ∀ j ∈ l.take i, j < l[i] := by
  have a := List.Pairwise.sublist (List.take_sublist (i+1) _) inc
  rw [List.take_succ_eq_append_getElem b] at a
  exact fun j m => (List.pairwise_append.mp a).2.2 _ m _ (by simp)

theorem split_right (inc : Increasing r) {i : Nat} (b : i < r.length) :
    ∀ j ∈ r.drop (i+1), r[i] < j := by
  have a := List.Pairwise.sublist (List.drop_sublist i _) inc
  rw [List.drop_eq_getElem_cons b] at a
  exact (List.pairwise_cons.mp a).1

theorem anchor (inc : Increasing (l ++ r)) {i : Nat} (b : i < l.length) (j : Nat) :
    InGap (l.take i) (r.drop j) l[i] :=
  ⟨split_left (List.pairwise_append.mp inc).1 b,fun _ m =>
    (List.pairwise_append.mp inc).2.2 _ (List.getElem_mem _) _ ((List.drop_sublist _ _).subset m)⟩

theorem cut (inc : Increasing (l ++ r)) (i j : Nat) :
    Increasing (l.take i ++ r.drop j) :=
  List.Pairwise.sublist ((List.take_sublist _ _).append (List.drop_sublist _ _)) inc

theorem InGap.cut {i : Index} (h : InGap l r i) (j k : Nat) :
    InGap (l.take j) (r.drop k) i :=
  ⟨fun _ m => h.1 _ ((List.take_sublist _ _).subset m),
   fun _ m => h.2 _ ((List.drop_sublist _ _).subset m)⟩

theorem Named.weaken {I F : Type} [Lean.Grind.Field F]
    {fs : List (Row I F)} {xs ys : List I} {f : Row I F} (h : Named fs xs f)
    (k : xs ⊆ ys) : Named fs ys f := by
  rcases h with h|⟨p,h,rfl⟩
  · exact .inl (h.weaken k)
  exact .inr ⟨p,h.weaken k,rfl⟩

structure Axes {F : Type} [Lean.Grind.Field F] [LT F] (fs : List (Row Index F))
    (l r : List Index) (u : Fin n → Row Index F) : Prop where
  named : ∀ k, Named fs (l ++ r) (u k)
  zero : ∀ k j, j ∈ l.take k.val ++ r.drop k.val → u k j = 0
  pos : ∀ k i, InGap (l.take k.val) (r.drop k.val) i → 0 < u k i

theorem axes (h : Model a U v) (rk : Rank (rows v ws) n) (inc : Increasing (l ++ r))
    (ll : l.length = n) (lr : r.length + 1 = n) :
    ∃ u : Fin n → Row Index (U.Power R), Axes (rows v ws) l r u := by
  have ex (k : Fin n) := oriented h (cut inc k.val k.val)
    (anchor inc (i:=k.val) (by omega) k.val) rk
    (by simp only [List.length_append,List.length_take,List.length_drop]; omega)
  let u := fun k => Classical.choose (ex k)
  have prop (k : Fin n) := Classical.choose_spec (ex k)
  exact ⟨u,fun k => (prop k).1.weaken
    ((List.take_sublist _ _).append (List.drop_sublist _ _)).subset,
    fun k => (prop k).2.1,fun k => (prop k).2.2⟩

theorem Axes.grow {u : Fin n → Row Index (U.Power R)}
    (ax : Axes (rows v ws) l r u) (h : Model a U v) (rk : Rank (rows v ws) n)
    (inc : Increasing (l ++ r)) (ll : l.length = n) (lr : r.length + 1 = n)
    {i j : Index} (gi : InGap l r i) (gj : InGap l r j) (ij : i < j)
    (k m : Fin n) (km : k.val+1 = m.val) :
    Frame.Tiny (u k j * u m i) (u k i * u m j) := by
  have kl : k.val < l.length := by omega
  have kr : k.val < r.length := by omega
  have rt : InGap (l.take k.val) (r.drop (k.val+1)) r[k.val] :=
    ⟨fun _ a => (List.pairwise_append.mp inc).2.2 _ ((List.take_sublist _ _).subset a)
      _ (List.getElem_mem _),split_right (List.pairwise_append.mp inc).2.1 kr⟩
  apply adjacent h (cut inc k.val (k.val+1)) rk
    (by simp only [List.length_append,List.length_take,List.length_drop]; omega)
    (anchor inc kl _) rt (gi.1 _ (List.getElem_mem _)) ij (gj.2 _ (List.getElem_mem _))
    (ax.named k).span (ax.named m).span _ _ _ (ax.pos _ _ (gi.cut _ _)) (ax.pos _ _ (gi.cut _ _))
  · intro x w
    refine ⟨ax.zero _ _ ?_,ax.zero _ _ ?_⟩
    · rw [List.drop_eq_getElem_cons kr]
      simp only [List.mem_append,List.mem_cons] at w ⊢
      exact w.imp_right Or.inr
    · rw [← km,List.take_succ_eq_append_getElem kl]
      simp only [List.mem_append,List.mem_singleton] at w ⊢
      exact w.imp_left Or.inl
  · apply ax.zero
    rw [List.drop_eq_getElem_cons kr]
    exact List.mem_append.mpr (.inr (.head _))
  · apply ax.zero
    rw [← km,List.take_succ_eq_append_getElem kl]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (.head _))))

end BM.Pivot
