module

public import EH26.FrameInterval

@[expose] public section

/-! Strict diagonal dominance for a change of frame. -/

namespace EH26.Frame
open Lean.Grind Std
variable {I G : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
    [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
    {d : Nat}

theorem largest {A : Type} (f : A → G) (active : A → Prop)
    (xs : List A) (ne : ∃ i ∈ xs, active i) :
    ∃ i ∈ xs, active i ∧ ∀ j ∈ xs, active j → f j ≤ f i := by
  induction xs with
  | nil => simp at ne
  | cons x xs ih =>
    by_cases tail : ∃ i ∈ xs, active i
    · obtain ⟨i,hi,ai,best⟩ := ih tail
      by_cases win : active x ∧ f i ≤ f x
      · refine ⟨x,by simp,win.1,?_⟩
        intro j hj aj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_refl _
        · exact le_trans (best _ hj aj) win.2
      · refine ⟨i,List.mem_cons_of_mem _ hi,ai,?_⟩
        intro j hj aj
        rcases List.mem_cons.mp hj with rfl | hj
        · grind
        · exact best _ hj aj
    · obtain ⟨i,hi,ai⟩ := ne
      rcases List.mem_cons.mp hi with rfl | hi
      · refine ⟨i,by simp,ai,?_⟩
        intro j hj aj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_refl _
        exact False.elim (tail ⟨j,hj,aj⟩)
      exact False.elim (tail ⟨i,hi,ai⟩)

theorem increasing_id (f : Fin d → Fin d) (inc : ∀ i j, i < j → f i < f j) :
    ∀ i, f i = i := by
  have lo (k : Nat) (hk : k < d) : k ≤ (f ⟨k,hk⟩).val := by
    induction k with
    | zero => omega
    | succ k ih =>
      have h : k < d := by omega
      have := inc ⟨k,h⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self k)
      specialize ih h
      omega
  have hi (k : Nat) (hk : k < d) : (f ⟨d-1-k,by omega⟩).val ≤ d-1-k := by
    induction k with
    | zero => omega
    | succ k ih =>
      specialize ih (by omega)
      have := inc ⟨d-1-(k+1),by omega⟩ ⟨d-1-k,by omega⟩ (by change d-1-(k+1) < d-1-k; omega)
      omega
  rintro ⟨i,hi'⟩
  have top := hi (d-1-i) (by omega)
  simp only [show d-1-(d-1-i) = i by omega] at top
  have := lo i hi'
  exact Fin.ext (Nat.le_antisymm top this)

/-- A row is supported on the nonzero entries of its matrix. -/
def Leads (u : I → Fin d → G) (m : Fin d → Fin d → G)
    (active : Fin d → Fin d → Prop) (x : I) (r s : Fin d) : Prop :=
  active r s ∧ ∀ t, active r t → t ≠ s → weight u m x r t < weight u m x r s

variable {u v : I → Fin d → G} {m : Fin d → Fin d → G}
    {active : Fin d → Fin d → Prop}

/-- No constraint is imposed on the output valuation at ties. -/
structure BothGrow (u v : I → Fin d → G) (m : Fin d → Fin d → G)
    (active : Fin d → Fin d → Prop) : Prop where
  dense : Dense I
  input : Growth u
  output : Growth v
  nonempty : ∀ r, ∃ s, active r s
  exactAt : ∀ x r s, Leads u m active x r s → v x r = weight u m x r s

theorem BothGrow.some_diagonal (h : BothGrow u v m active) (a b : I) (ab : a < b) :
    ∃ x, a < x ∧ x < b ∧ ∀ r, Leads u m active x r r := by
  obtain ⟨x,y,ax,xy,yb,sep⟩ := separated h.dense h.input m a b ab
  have good (r : Fin d) : ∃ s, Leads u m active x r s ∧ Leads u m active y r s := by
    obtain ⟨s,hs⟩ := h.nonempty r
    obtain ⟨t,_,ht,best⟩ := largest (weight u m x r) (active r) (List.finRange d)
      ⟨s,by simp [List.finRange],hs⟩
    have wins (i : Fin d) (hi : active r i) (ne : i ≠ t) :
        weight u m x r i < weight u m x r t ∧ weight u m y r i < weight u m y r t := by
      rcases sep r i t ne with won | lost
      · exact won
      · exact False.elim (Preorder.not_ge_of_lt lost.1 (best i (by simp [List.finRange]) hi))
    exact ⟨t,⟨ht,fun i hi ne => (wins i hi ne).1⟩,ht,fun i hi ne => (wins i hi ne).2⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice good
  have eq (r : Fin d) : v y r - v x r = u y (f r) - u x (f r) := by
    rw [h.exactAt y r (f r) (hf r).2,h.exactAt x r (f r) (hf r).1]
    unfold weight
    grind
  have inc (r s : Fin d) (rs : r < s) : f r < f s := by
    have hh := h.output x y xy r s rs
    rw [eq r,eq s] at hh
    by_cases e : f r = f s
    · rw [e] at hh
      exact False.elim (Preorder.lt_irrefl _ hh)
    by_cases e' : f s < f r
    · exact False.elim (Preorder.not_gt_of_lt (h.input x y xy _ _ e') hh)
    omega
  refine ⟨x,ax,Preorder.lt_trans xy yb,fun r => ?_⟩
  have q := (hf r).1
  rwa [increasing_id f inc r] at q

/-- No endpoint assumption is made on the string. The protected point
itself must have neighbors on both sides. -/
theorem BothGrow.diagonal (h : BothGrow u v m active) (a x b : I)
    (ax : a < x) (xb : x < b) (r : Fin d) : Leads u m active x r r := by
  obtain ⟨l,_,lx,left⟩ := h.some_diagonal _ _ ax
  obtain ⟨z,xz,_,right⟩ := h.some_diagonal _ _ xb
  refine ⟨(left r).1,?_⟩
  intro s hs ne
  by_cases sr : s < r
  · exact propagate h.input m lx sr (Preorder.le_of_lt ((left r).2 s hs ne))
  by_cases e : weight u m x r r ≤ weight u m x r s
  · exact False.elim (Preorder.not_gt_of_lt ((right r).2 s hs ne)
      (propagate h.input m xz (by omega) e))
  grind

end EH26.Frame
