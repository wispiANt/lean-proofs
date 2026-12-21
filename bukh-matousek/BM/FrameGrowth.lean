module

public import BM.FrameChart

@[expose] public section

/-! Adjacent growth of moving positive coordinates, without determinants
in dimensions larger than two. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {ws : List (Lift.Word a.dim)} {l r : List Index} {s t i j : Index}

theorem InGap.out (h : InGap l r i) : i ∉ l ++ r := by
  intro m
  rcases List.mem_append.mp m with u|u
  · exact Preorder.ne_of_lt (h.1 _ u) rfl
  exact Preorder.ne_of_lt (h.2 _ u) rfl

theorem InGap.pair (gs : InGap l r s) (gt : InGap l r t)
    (inc : Increasing (l ++ r)) (ne : s ≠ t) : (s::t::(l ++ r)).Nodup :=
  List.nodup_cons.mpr ⟨by simp [ne,gs.out],
    List.nodup_cons.mpr ⟨gt.out,inc.imp (fun h => Preorder.ne_of_lt h)⟩⟩

theorem tiny_cancel {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] {a b c d u v w z : F}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (left : u * c = a * w) (right : v * d = b * z)
    (h : Frame.Tiny (a*d) (c*b)) : Frame.Tiny (z*u) (v*w) := by
  intro n
  have hl : a * d * (u*v) = z*u * (a*b) := by grind
  have hr : c * b * (u*v) = v*w * (a*b) := by grind
  have t := OrderedRing.mul_lt_mul_of_pos_right (h n) (OrderedRing.mul_pos hu hv)
  rw [Frame.Natural.mul_factor,hl,hr,← Frame.Natural.mul_factor] at t
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos ha hb)).mp t

theorem adjacent (h : Model a U v) (inc : Increasing (l ++ r))
    {n : Nat} (rk : Rank (rows v ws) n) (len : (l ++ r).length+2 = n)
    (gs : InGap l r s) (gt : InGap l r t)
    (si : s < i) (ij : i < j) (jt : j < t)
    {f g : Row Index (U.Power R)} (hf : Span (rows v ws) f) (hg : Span (rows v ws) g)
    (zero : ∀ z ∈ l ++ r, f z = 0 ∧ g z = 0)
    (ft : f t = 0) (gz : g s = 0) (fi : 0 < f i) (gi : 0 < g i) :
    Frame.Tiny (f j * g i) (f i * g j) := by
  have it := Preorder.lt_trans ij jt
  have st := Preorder.lt_trans si it
  have gap : InGap l r i :=
    ⟨fun z m => Preorder.lt_trans (gs.1 z m) si,fun z m => Preorder.lt_trans it (gt.2 z m)⟩
  obtain ⟨p,q,bp,bq,z,nz⟩ := rk.pair (gs.pair gt inc (Preorder.ne_of_lt st)) len
  have ex : ∃ p q, Built (rows v ws) (l ++ r) p ∧ Built (rows v ws) (l ++ r) q ∧
      (∀ j ∈ l ++ r, p j = 0 ∧ q j = 0) ∧ 0 < bracket p q s t := by
    by_cases b : 0 < bracket p q s t
    · exact ⟨p,q,bp,bq,z,b⟩
    refine ⟨q,p,bq,bp,fun x m => (z x m).symm,?_⟩
    rw [show bracket q p s t = 0 - bracket p q s t by unfold bracket; grind]
    grind
  obtain ⟨p,q,bp,bq,z,pos⟩ := ex
  have positive := bracket_pos h inc bp bq gs gt st pos
  have small := bracket_grows h inc bp bq gs gt pos si ij jt
  have lp : Span (rows v ws) (fun x => bracket p q s x) := by
    have eq : (fun x => bracket p q s x) = kill p s q := by funext x; unfold bracket kill; grind
    rw [eq]; exact bp.span.kill_mem bq.span _
  have rp : Span (rows v ws) (fun x => bracket p q x t) := by
    have eq : (fun x => bracket p q x t) = kill q t p := by funext x; unfold bracket kill; grind
    rw [eq]; exact bq.span.kill_mem bp.span _
  apply tiny_cancel (positive _ _ gs gap si) (positive _ _ gap gt it) gi fi _ _ small
  · exact rk.ratio (gs.pair gap inc (Preorder.ne_of_lt si)) len hg lp
      (fun x m => ⟨(zero x m).2,by have := z x m; unfold bracket; grind⟩) gz
      (by unfold bracket; grind) j
  · exact rk.ratio (gt.pair gap inc (Preorder.ne_of_gt it)) len hf rp
      (fun x m => ⟨(zero x m).1,by have := z x m; unfold bracket; grind⟩) ft
      (by unfold bracket; grind) j

end BM.Pivot
