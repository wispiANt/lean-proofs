module

public import EH26.TrajectoryLimit

@[expose] public section

/-! Compactness for sweep games. Satisfy all tuple conditions and all
ordered-field comparisons in one extension of the original field. -/
noncomputable section
namespace EH26.Trajectory
open Std EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {I A B F : Type} [LT I] [Lean.Grind.Field F] [LT F]

structure Profile (s : Schedule A) (T : EndTest A) (c : I → A) (v : I → Tape F) : Prop where
  typed : ∀ i, Typed s (v i)
  tests : ∀ xs : List I, Increasing xs → ∀ p, T (xs.map c) p → p.holds (ops F) (read (xs.map v))
  coherent : ∀ xs : List I, Increasing xs → ∀ D, Coherent D s (xs.map (logged c v))

variable [LE I] [LawfulOrderLT I] [IsLinearOrder I]

theorem compact {s : Schedule A} {T : EndTest A} (h : Unbounded s F T) (c : I → A) :
    ∃ U : Ultra (List (Task I)), ∃ v : I → Tape (U.Power F), Profile s T c v := by
  obtain ⟨U,fine⟩ := Ultra.fine (Task I)
  obtain ⟨v,ok⟩ := Classical.axiomOfChoice (simultaneous c h)
  have event (xs : List I) (inc : Increasing xs) (D : Fragment) :
      U.large (fun t => Coherent D s (xs.map (logged c (v t))) ∧
        Accept T (xs.map (logged c (v t))) ∧ ∀ i ∈ xs, Typed s (v t i)) :=
    U.mono (fine ⟨xs,D⟩) (fun t m => ok t _ m inc)
  refine ⟨U,U.gather v,?_,?_,?_⟩
  · intro i
    exact U.typed s (fun t => v t i)
      (U.mono (event [i] (by simp [Increasing]) ⟨0,[]⟩) (fun _ b => b.2.2 i (by simp)))
  · intro xs inc p m
    have z := U.accept T xs c v (U.mono (event xs inc ⟨0,[]⟩) (fun _ b => b.2.1))
    have q := z _ (List.Sublist.refl _) p (by rw [List.map_map]; exact m)
    rw [List.map_map] at q
    exact q
  · intro xs inc D
    exact U.coherent D s xs c v (U.mono (event xs inc D) (fun _ b => b.1))

/-- In particular the extension has the exact IVT hypothesis needed
by the verified scalar decision and library construction. -/
theorem real_profile {s : Schedule A} {T : EndTest A}
    (h : Unbounded s R T) (c : I → A) :
    ∃ U : Ultra (List (Task I)), P.IVT (U.Power R) ∧
      ∃ v : I → Tape (U.Power R), Profile s T c v := by
  obtain ⟨U,m⟩ := compact h c
  exact ⟨U,U.ivt R.ivt,m⟩

theorem union {xs ys : List I} (x : Increasing xs) (y : Increasing ys) :
    ∃ zs : List I, Increasing zs ∧ xs.Sublist zs ∧ ys.Sublist zs := by
  obtain ⟨zs,h,m⟩ := sorted (xs ++ ys)
  exact ⟨_,h,embed x h (fun _ z => m (List.mem_append_left _ z)),
    embed y h (fun _ z => m (List.mem_append_right _ z))⟩

/-- Tuple projection in traversal order. Agree only on answers already
seen. Compare every formula with the current player's tuple visible. -/
theorem projection {s : Schedule A} {l : Round A B} {c : I → B} {v : I → Tape F}
    (h : ∀ xs : List I, Increasing xs → ∀ D, Coherent D (.play s l) (xs.map (logged c v)))
    (ps : List I) (a : I) (fs qs : List I) (b : I) (gs : List I)
    (x : Increasing (orient l.back (ps ++ a::fs)))
    (y : Increasing (orient l.back (qs ++ b::gs)))
    (past : ps.map c = qs.map c)
    (now : l.prior (c a) = l.prior (c b))
    (later : fs.map (l.prior ∘ c) = gs.map (l.prior ∘ c)) (p : Sentence) :
    let f := logged c v
    p.holds (ops F) (snapshot (ps.map f) (f a) (fs.map f)) ↔
      p.holds (ops F) (snapshot (qs.map f) (f b) (gs.map f)) := by
  intro f
  obtain ⟨zs,inc,t,u⟩ := union x y
  have sub (us : List I) (i : I) (vs : List I)
      (e : (orient l.back (us ++ i::vs)).Sublist zs) :
      (us.map f ++ f i::vs.map f).Sublist (orient l.back (zs.map f)) := by
    have k := (orient_iff (back := l.back)).mpr e
    rw [orient_twice] at k
    rw [← orient_map]
    simpa using k.map f
  obtain ⟨_,k⟩ := h zs inc ⟨max ps.length fs.length,[p]⟩
  apply k _ _ _ _ _ _ (sub _ _ _ t) (sub _ _ _ u) _ _ _ p (by simp)
  · simpa only [List.length_map] using Nat.le_max_left ps.length fs.length
  · simpa only [List.length_map] using Nat.le_max_right ps.length fs.length
  exact ⟨by rw [List.map_map,List.map_map]; exact past,now,
    by rw [List.map_map,List.map_map]; exact later⟩

end EH26.Trajectory
