module

public import BM.FrameAnchors

@[expose] public section

/-! The common inverse only depends on the exterior tuples. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {ws : List (Lift.Word a.dim)} {l r : List Index} {n : Nat}

theorem range_inc (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [lt]

theorem range_full {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

theorem Axes.recover {u : Fin n → Row Index (U.Power R)}
    (ax : Axes (rows v ws) l r u) (rk : Rank (rows v ws) n)
    (inc : Increasing (l ++ r)) (ll : l.length = n)
    {f : Row Index (U.Power R)} (mf : f ∈ rows v ws) :
    ∃ c, (∀ i, Known (rows v ws) (l ++ r) (c i)) ∧
      ∀ j, f j = combination (List.finRange n) u c j := by
  let t := fun i : Fin n => l[i.val]'(by omega)
  have tm (i : Fin n) : t i ∈ l ++ r := List.mem_append.mpr (.inl (List.getElem_mem _))
  have diag (i : Fin n) : u i (t i) ≠ 0 :=
    Preorder.ne_of_gt (ax.pos i _ (anchor inc (by omega) _))
  have z (i j : Fin n) (lt : i < j) : u j (t i) = 0 := by
    apply ax.zero
    apply List.mem_append.mpr
    left
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,by simp; omega,by simp [t]⟩
  have nd : (List.finRange n).Nodup := (range_inc n).imp (by intro i j h; omega)
  obtain ⟨c,hc,e⟩ := triangle (List.finRange n) (range_inc n) nd t u diag z
    (fun i j => (ax.named i).known (tm j)) f (fun i _ _ w => w _ (tm i) _ mf)
  refine ⟨c,hc,fun j => ?_⟩
  have ndl : l.Nodup := (List.pairwise_append.mp inc).1.imp (fun h => Preorder.ne_of_lt h)
  have eq := rk.unique ndl ll ((Span.base mf).sub
    (span_combination (List.finRange n) u c (fun k => (ax.named k).span))) (by
      intro s m
      obtain ⟨k,b,rfl⟩ := List.getElem_of_mem m
      have a : f l[k] = combination (List.finRange n) u c l[k] :=
        e ⟨k,by omega⟩ (range_full _)
      rw [a]; grind) j
  grind

structure Good {d : Nat} (v : Index → Tape (U.Power R)) (ws : List (Lift.Word d))
    (l r : List Index) (u : Index → Fin n → U.Power R)
    (C : Fin n → Fin (ws.length+1) → U.Power R) : Prop where
  pos : ∀ i, InGap l r i → ∀ j, 0 < u i j
  grow : ∀ i j, InGap l r i → InGap l r j → i < j → ∀ k m : Fin n, k.val+1 = m.val →
    Frame.Tiny (u j k * u i m) (u i k * u j m)
  expand : ∀ i j, Frame.total (List.finRange n) (fun k => u i k * C k j) =
    Lift.column ws (fun z => v i 0 z.val) j
  named : ∀ k, Named (rows v ws) (l ++ r) (fun i => u i k)
  known : ∀ i j, Known (rows v ws) (l ++ r) (C i j)

theorem frame_at (h : Model a U v) (rk : Rank (rows v ws) n)
    (inc : Increasing (l ++ r)) (ll : l.length = n) (lr : r.length + 1 = n) :
    ∃ u C, Good v ws l r (n:=n) u C := by
  obtain ⟨u,ax⟩ := axes h rk inc ll lr
  have ex (j : Fin (ws.length+1)) := ax.recover rk inc ll
    (List.mem_map.mpr ⟨j,range_full j,rfl⟩)
  let C := fun i j => Classical.choose (ex j) i
  exact ⟨fun i j => u j i,C,fun i gi k => ax.pos k i (gi.cut _ _),
    fun _ _ gi gj ij => ax.grow h rk inc ll lr gi gj ij,
    fun i j => ((Classical.choose_spec (ex j)).2 i).symm,ax.named,
    fun i j => (Classical.choose_spec (ex j)).1 i⟩
end BM.Pivot
