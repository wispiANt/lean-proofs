module

public import EH26.Det48Read

/-! Triangular inversion on the left sample columns. Starting at the
last coordinate, successively remove the error in one more output row. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {F : Type} [Field F] {n d : Nat}

theorem apply_delta (x : Col F d) (i : Fin d) : applyMat (delta F) x i = x i := by
  have h := Form.linear (rows:=[i]) (F:=F) (.proj i (by simp)) x
  have symm : ∀ j : Fin d, delta F j i = delta F i j := by
    intro j
    unfold delta
    split <;> split <;> grind
  simpa only [symm] using! h

def update (D : Rect F d n) (P : Rect F n d) (v : Col F n) (i : Fin d) :
    Rect F n d := fun a j =>
  P a j - (v a * (applyMat D v i)⁻¹) * (compose D P i j - delta F i j)

theorem apply_update (D : Rect F d n) (P : Rect F n d) (v : Col F n) (i : Fin d)
    (x : Col F d) :
    applyMat (update D P v i) x = fun a => applyMat P x a -
      ((applyMat D (applyMat P x) i - x i) * (applyMat D v i)⁻¹) * v a := by
  funext a
  rw [apply_compose,← apply_delta x i]
  simp only [applyMat,update,
    show ∀ b c e : F, (b-c)*e = b*e - c*e by intros; grind,
    Semiring.mul_assoc,total_sub,total_factor]
  grind

theorem sorted (d : Nat) : (List.finRange d).Pairwise (· < ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.finRange_succ,List.pairwise_cons]
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      show 0 < j.val + 1
      omega
    rw [List.pairwise_map]
    exact ih.imp (fun h => by simp [h])

theorem solve (D : Rect F d n) (V : Fin d → Col F n)
    (upper : ∀ i j, i < j → applyMat D (V i) j = 0)
    (diag : ∀ i, applyMat D (V i) i ≠ 0)
    (is : List (Fin d)) (order : is.Pairwise (· < ·)) :
    ∃ P : Rect F n d,
      (∀ x i, i ∈ is → applyMat D (applyMat P x) i = x i) ∧
      (∀ i ∈ is, applyMat P (applyMat D (V i)) = V i) ∧
      (∀ x, (∀ i ∈ is, x i = 0) → applyMat P x = fun _ => 0) := by
  induction is with
  | nil =>
    refine ⟨fun _ _ => 0,by simp,by simp,?_⟩
    intro x _
    funext i
    exact total_zero _ _ (fun _ _ => Semiring.zero_mul _)
  | cons i is ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨P,ok,recover,zero⟩ := ih tail
    have pivot := Field.inv_mul_cancel (diag i)
    refine ⟨update D P (V i) i,?_,?_,?_⟩
    · intro x j hj
      rw [apply_update,apply_mix]
      dsimp only
      rcases List.mem_cons.mp hj with rfl | h
      · rw [Semiring.mul_assoc,pivot]
        grind
      · rw [ok _ j h,upper i j (lt j h)]
        grind
    · intro j hj
      rw [apply_update]
      rcases List.mem_cons.mp hj with e | h
      · subst j
        rw [zero _ (fun k hk => upper i k (lt k hk)),apply_zero]
        funext a
        have := Field.mul_inv_cancel (diag i)
        grind
      rw [recover j h]
      funext a
      grind
    · intro x h
      rw [apply_update,zero x (fun k hk => h k (List.mem_cons_of_mem _ hk)),
        apply_zero,h i (by simp)]
      funext a
      grind

theorem triangular (D : Rect F d n) (left : List (Col F n)) (len : left.length = d)
    (upper : ∀ i j : Fin d, i < j → applyMat D (left.get ⟨i.val,by omega⟩) j = 0)
    (diag : ∀ i : Fin d, applyMat D (left.get ⟨i.val,by omega⟩) i ≠ 0) :
    ∃ C : Rect F n d, compose D C = delta F ∧
      ∀ v, Span left v → applyMat C (applyMat D v) = v := by
  obtain ⟨C,ok,recover,_⟩ := solve D (fun i => (left.get ⟨i.val,by omega⟩)) upper diag _ (sorted d)
  refine ⟨C,?_,span_induction _ _ _ ?_⟩
  · funext i j
    have h := ok (delta F j) i (by simp [List.finRange])
    rw [apply_compose,apply_unit] at h
    rw [h]
    unfold delta
    split <;> split <;> grind
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact recover ⟨j,by omega⟩ (by simp [List.finRange])

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem inverse (rows : List (Fin n)) (sgn : F) (left R : List (Col F n)) (d : Nat)
    (len : left.length = d)
    (diag : ∀ i : Fin d, coord rows sgn left R (left.get ⟨i.val,by omega⟩) i.val ≠ 0) :
    ∃ C : Rect F n d, compose (read rows sgn left R d) C = delta F ∧
      ∀ v, Span left v → applyMat C (applyMat (read rows sgn left R d) v) = v := by
  apply triangular _ _ len
  · intro i j ij
    have mem : (left.get ⟨i.val,by omega⟩) ∈ left.take j.val := by
      have hi : i.val < (left.take j.val).length := by simp; omega
      simpa using List.getElem_mem hi
    rw [apply_read,coord,col_repeat_left _ _ _ _ mem,Semiring.mul_zero]
  intro i
  rw [apply_read]
  exact diag i

end EH26.Frame.Det48
