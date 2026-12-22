module

public import EH26.Det48Inverse
public import EH26.Seed48Model

/-! The determinant table is definable over the samples. Recover
inverse entries successively from the triangular sample equations. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Lean.Grind Det48 Cells.Fiber EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {n d : Nat} {K : F → Prop} (c : Closed K)
include c

theorem zero : K 0 := by simpa [ops,Ring.intCast_zero] using c.int 0
theorem one : K 1 := by simpa [ops,Ring.intCast_one] using c.int 1

theorem sub {a b : F} (h : K a) (k : K b) : K (a-b) := by
  have neg : K (-1) := by simpa [ops,Ring.intCast_neg,Ring.intCast_one] using c.int (-1)
  rw [show a-b = a + -1*b by grind]
  exact c.add _ _ h (c.mul _ _ neg k)

theorem solved {a b x : F} (h : K a) (k : K b) (nz : b ≠ 0) (eq : a = x*b) : K x := by
  let l : List F := [0-a,b]
  have evl (z : F) : P.H l z = 0-a+z*b := by
    simp only [l,P.val_H,ev_cons,ev_nil,Semiring.mul_zero,AddCommMonoid.add_zero]
  refine c.root l (by simp [l,sub c (zero c) h,k]) ?_ x (by rw [evl]; grind)
  intro e
  have v := evl 0
  have w := evl 1
  rw [e,P.val_zero] at v w
  grind

theorem sum {A : Type} (is : List A) (f : A → F) (h : ∀ i ∈ is, K (f i)) :
    K (total is f) := by
  induction is with
  | nil => exact zero c
  | cons i is ih =>
    exact c.add _ _ (h _ List.mem_cons_self) (ih fun j m => h _ (List.mem_cons_of_mem _ m))

theorem wedge_closed (f : Col F n → F) (g : List (Col F n) → F)
    (hf : ∀ v, (∀ i, K (v i)) → K (f v))
    (hg : ∀ vs, (∀ v ∈ vs, ∀ i, K (v i)) → K (g vs))
    (vs : List (Col F n)) (h : ∀ v ∈ vs, ∀ i, K (v i)) : K (wedge f g vs) := by
  induction vs generalizing g with
  | nil => exact zero c
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [wedge]
    exact sub c (c.mul _ _ (hf _ a) (hg _ b))
      (ih _ (fun ys m => hg _ (List.forall_mem_cons.mpr ⟨a,m⟩)) b)

theorem det_closed (rows : List (Fin n)) (vs : List (Col F n))
    (h : ∀ v ∈ vs, ∀ i, K (v i)) : K (det rows vs) := by
  induction rows generalizing vs with
  | nil => simp only [det]; split <;> first | exact one c | exact zero c
  | cons i rows ih =>
    exact wedge_closed c _ _ (fun _ u => u i) ih vs h

theorem read_closed (rows : List (Fin n)) {sgn : F} (sg : K sgn)
    {L R : List (Col F n)} (l : ∀ v ∈ L, ∀ i, K (v i))
    (r : ∀ v ∈ R, ∀ i, K (v i)) (i : Fin d) (j : Fin n) :
    K (read rows sgn L R d i j) := by
  apply c.mul _ _ sg
  apply det_closed c
  intro v m k
  rcases List.mem_append.mp m with a|a
  · exact l v (List.mem_of_mem_take a) k
  rcases List.mem_cons.mp a with rfl|b
  · unfold delta; split <;> first | exact one c | exact zero c
  exact r v (List.mem_of_mem_drop b) k

theorem inverse_closed (D : Rect F d n) (B : Rect F n d) (V : Fin d → Col F n)
    (kd : ∀ i j, K (D i j)) (kv : ∀ i j, K (V i j))
    (upper : ∀ i j, i < j → applyMat D (V i) j = 0)
    (diag : ∀ i, applyMat D (V i) i ≠ 0)
    (left : ∀ i, applyMat B (applyMat D (V i)) = V i)
    (a : Fin n) (i : Fin d) : K (B a i) := by
  have u (i j : Fin d) : K (applyMat D (V i) j) :=
    sum c _ _ fun k _ => c.mul _ _ (kd j k) (kv i k)
  induction i using WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) with
  | h i ih =>
    let f (j : Fin d) := B a j * applyMat D (V i) j
    let rest (j : Fin d) := if i = j then 0 else f j
    have k : K (total (List.finRange d) rest) := by
      apply sum c
      intro j _
      unfold rest f
      split
      · exact zero c
      · rename_i ne
        by_cases t : i < j
        · rw [upper i j t,Semiring.mul_zero]; exact zero c
        exact c.mul _ _ (ih j (show j.val < i.val by omega)) (u i j)
    have eq : V i a = total (List.finRange d) f := congrFun (left i).symm a
    have split : f = fun j => rest j + (if i = j then f i else 0) := by
      funext j; unfold rest; split <;> grind
    rw [split,total_add,total_unit _ rows_distinct i (by simp [List.finRange])] at eq
    exact solved c (sub c (kv i a) k) (u i i) (diag i)
      (show _ = f i by grind)

end EH26.Frame.Seed48
