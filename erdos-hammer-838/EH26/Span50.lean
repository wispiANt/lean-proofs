module

public import EH26.Source50

/-! Recover the image of the inverse matrix from raw samples.
No frame coefficients have to be added to the auxiliary profile. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Span50
open Std Lean.Grind Trajectory Gap45 Det48 Natural
variable {F I : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [LT I] [LE I] [LawfulOrderLT I] [IsLinearOrder I] {n d : Nat}

theorem independent (dense : Dense I) (x y : I) (xy : x < y) (u : I → Col F d)
    (pos : ∀ i j, 0 < u i j) (g : Growth (fun i => values (Natural.value F) (u i)))
    (a : Col F d) (h : ∀ i, total (List.finRange d) (fun j => a j * u i j) = 0)
    (r : Fin d) : a r = 0 := by
  apply Classical.byContradiction
  intro nr
  obtain ⟨z,_,_,_,_,sep⟩ := separated dense g (fun _ i => val (a i)) x y xy
  obtain ⟨k,hk,nz,best⟩ := largest (fun i => val (a i) + val (u z i))
    (fun i => a i ≠ 0) (List.finRange d) ⟨r,by simp [List.finRange],nr⟩
  have p j := Preorder.ne_of_gt (pos z j)
  have nk : a k * u z k ≠ 0 := fun e => p k ((Field.of_mul_eq_zero e).resolve_left nz)
  refine (total_leader (Natural.value F) _ rows_distinct k hk (fun i => a i * u z i) nk ?_).1 (h z)
  intro i hi ne ni
  have ai : a i ≠ 0 := fun e => ni (by change a i * u z i = 0; rw [e,Semiring.zero_mul])
  change val (a i * u z i) < val (a k * u z k)
  rw [Natural.mul ai (p i), Natural.mul nz (p k)]
  rcases sep r i k ne with t|t
  · exact t.1
  · exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le t.1 (best i hi ai)))

omit [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem expand {rows : List (Fin n)} {f : Col F n → F} (h : Form rows f)
    (C : Rect F n d) (w : Col F d) :
    total (List.finRange d) (fun j => f (fun i => C i j) * w j) = f (applyMat C w) := by
  induction h with
  | proj => rfl
  | zero => exact total_zero _ _ (fun _ _ => Semiring.zero_mul _)
  | mul t _ ih => simp only [Semiring.mul_assoc,total_factor,ih]
  | sub _ _ ih ik =>
    simp only [show ∀ a b c : F, (a-b)*c = a*c - b*c by intros; grind,total_sub,ih,ik]

omit [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem kills {rows : List (Fin n)} {f : Col F n → F} (h : Form rows f)
    {S : List (Col F n)} (z : ∀ x ∈ S, f x = 0) {v} (hv : Span S v) : f v = 0 := by
  induction hv with
  | zero =>
    rw [← h.linear]
    exact total_zero _ _ (fun _ _ => Semiring.mul_zero _)
  | sample e => exact z _ e
  | @mix x y _ _ t ix iy =>
    have e : f (fun i => x i - t * y i) = f x - t * f y := by
      clear ix iy z
      induction h with
      | proj => rfl
      | zero => grind
      | mul _ _ ih => dsimp only; rw [ih]; grind
      | sub _ _ ih ik => dsimp only; rw [ih,ik]; grind
    rw [e,ix,iy]; grind

theorem image (dense : Dense I) (x y : I) (xy : x < y) (u : I → Col F d)
    (pos : ∀ i j, 0 < u i j) (g : Growth (fun i => values (Natural.value F) (u i)))
    (C : Rect F n d) (rows : List (Fin n)) (S : List (Col F n)) (nz : det rows S ≠ 0)
    (h : ∀ i, Span S (applyMat C (u i))) (w : Col F d) : Span S (applyMat C w) := by
  apply span_minor rows S _ nz
  intro i
  have e := det_first (F := F) (i::rows) S
  rw [← expand e C w]
  apply total_zero
  intro j _
  have z := independent dense x y xy u pos g
    (fun r => det (i::rows) ((fun k => C k r)::S)) (by
      intro q
      rw [expand e C (u q)]
      exact kills e (fun v hv => col_repeat _ v [] S hv) (h q)) j
  exact (congrArg (· * w j) z).trans (Semiring.zero_mul _)

end EH26.Frame.Span50
