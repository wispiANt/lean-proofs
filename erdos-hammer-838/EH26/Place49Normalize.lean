module

public import EH26.Place49Order
public import EH26.Seed48

/-! Divide each coordinate by its value at the reference
column of the corresponding color. Scale the columns of the inverse
by the opposite factor. This acts on actual matrices, independently
of the layout used to describe them before normalization. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Lean.Grind Trajectory Gap45
variable {F C : Type} [Field F] {k n m : Nat}

def divideRows (a : Col F k) (D : Rect F k n) : Rect F k n :=
  fun i j => (a i)⁻¹ * D i j

def scaleCols (a : Col F k) (B : Rect F n k) : Rect F n k :=
  fun i j => B i j * a j

theorem divide_eval (a : Col F k) (D : Rect F k n) (v : Col F n) (i : Fin k) :
    applyMat (divideRows a D) v i = (a i)⁻¹ * applyMat D v i := by
  simp only [applyMat,divideRows,Semiring.mul_assoc,total_factor]

theorem reference (D : Rect F k n) (v : Col F n) (nz : ∀ i, applyMat D v i ≠ 0) :
    applyMat (divideRows (applyMat D v) D) v = (fun _ => 1) := by
  funext i
  rw [divide_eval,Field.inv_mul_cancel (nz i)]

theorem inverse (a : Col F k) (nz : ∀ i, a i ≠ 0) (D : Rect F k n) (B : Rect F n k)
    (eq : compose D B = delta F) :
    compose (divideRows a D) (scaleCols a B) = delta F := by
  funext i j
  have expand : compose (divideRows a D) (scaleCols a B) i j =
      ((a i)⁻¹ * a j) * compose D B i j := by
    unfold compose
    rw [← total_factor]
    apply congrArg (total _)
    funext r
    unfold divideRows scaleCols
    grind
  rw [expand,eq]
  by_cases e : i = j
  · subst j
    rw [Field.inv_mul_cancel (nz i),Semiring.one_mul]
  simp only [delta,if_neg e,Semiring.mul_zero]

theorem recover (a : Col F k) (nz : ∀ i, a i ≠ 0) (D : Rect F k n) (B : Rect F n k)
    (v : Col F n) :
    applyMat (scaleCols a B) (applyMat (divideRows a D) v) = applyMat B (applyMat D v) := by
  funext i
  apply congrArg (total (List.finRange k))
  funext r
  change B i r * a r * applyMat (divideRows a D) v r = B i r * applyMat D v r
  rw [divide_eval,Semiring.mul_assoc,← Semiring.mul_assoc (a r),Field.mul_inv_cancel (nz r),
    Semiring.one_mul]

variable [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem growth (a : Col F k) (pos : ∀ i, 0 < a i) (D : Rect F k n) (v w : Col F n)
    (h : Seed48.Layout.Growth D v w) : Seed48.Layout.Growth (divideRows a D) v w := by
  intro i j ij
  have p := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (pos i))
    (Field.IsOrdered.inv_pos_iff.mpr (pos j))
  have q := OrderedRing.mul_lt_mul_of_pos_left (h i j ij) p
  simp only [divide_eval]
  grind

structure Normalized (d : Data C F) (L : Seed48.Layout C n m) (J : Window)
    (ref : C → Index) (D : ∀ b, Rect F (L.dim b) n) (B : ∀ b, Rect F n (L.dim b)) : Prop where
  inverse : ∀ b, compose (D b) (B b) = delta F
  unit : ∀ b, applyMat (D b) (L.vector d (ref b)) = fun _ => 1
  column : ∀ i, J.In i →
    let b := d.color i
    applyMat (B b) (applyMat (D b) (L.vector d i)) = L.vector d i ∧
    ∀ j, 0 < applyMat (D b) (L.vector d i) j
  pair : ∀ i j, J.In i → J.In j → i < j → d.color i = d.color j →
    Seed48.Layout.Growth (D (d.color i)) (L.vector d i) (L.vector d j)

def divisors (d : Data C F) (L : Seed48.Layout C n m) (z : Fin m → F)
    (ref : C → Index) (b : C) := applyMat (L.readD b z) (L.vector d (ref b))

theorem normalize {d : Data C F} {L : Seed48.Layout C n m} {z : Fin m → F} {J : Window}
    (P : Plan d.color J) (h : Seed48.Works d L z J) :
    (∀ b i, 0 < divisors d L z P.ref b i) ∧
    Normalized d L J P.ref
      (fun b => divideRows (divisors d L z P.ref b) (L.readD b z))
      (fun b => scaleCols (divisors d L z P.ref b) (L.readB b z)) := by
  let a := divisors d L z P.ref
  have pos (b : C) : ∀ i, 0 < a b i := by
    have k := (h.column (P.ref b) (P.rIn.incl (P.reference b).1)).2
    rw [(P.reference b).2] at k
    exact k
  have nz (b : C) (i : Fin (L.dim b)) : a b i ≠ 0 := Preorder.ne_of_gt (pos b i)
  refine ⟨pos,fun b => inverse _ (nz b) _ _ (h.inverse b),
    fun b => reference _ _ (nz b),?_,?_⟩
  · intro i m
    refine ⟨(recover _ (nz _) _ _ _).trans (h.column i m).1,fun j => ?_⟩
    rw [divide_eval]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (pos _ j)) ((h.column i m).2 j)
  exact fun i j u v t e => growth _ (pos _) _ _ _ (h.pair i j u v t e)

end EH26.Frame.Place49
