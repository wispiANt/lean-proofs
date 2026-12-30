module

public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler
variable {α : Type}

/-- Each incident edge contributes either one to the distinguished
vertex or its other endpoint to the selection. -/
def star : List α → (Nat → List α → Nat) → Nat
  | [], f => f 0 []
  | x :: l, f => star l (fun i s => f (i+1) s) + star l (fun i s => f i (x :: s))

theorem star_ext (L : List α) {f g : Nat → List α → Nat}
    (eq : ∀ i s, i+s.length = L.length → f i s = g i s) : star L f = star L g := by
  induction L generalizing f g with
  | nil => exact eq 0 [] rfl
  | cons x l ih =>
    rw [star,star]
    apply congr (congrArg Nat.add (ih (fun i s h => eq (i+1) s (by
      rw [List.length_cons]
      omega))))
    apply ih
    intro i s h
    exact eq i (x :: s) (by simp only [List.length_cons]; omega)

theorem star_add (L : List α) (f g : Nat → List α → Nat) :
    star L (fun i s => f i s + g i s) = star L f + star L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons x l ih =>
    simp only [star]
    rw [ih (fun i s => f (i+1) s) (fun i s => g (i+1) s),
      ih (fun i s => f i (x :: s)) (fun i s => g i (x :: s))]
    omega

theorem star_zero (L : List α) : star L (fun _ _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x l ih => simp only [star,ih,Nat.zero_add]

private theorem star_length (L : List α) (j : Nat) (f : List α → Nat) :
    star L (fun _ s => if j = s.length then f s else 0) = half j L f := by
  induction L generalizing j f with
  | nil => cases j <;> simp [star,half]
  | cons x l ih =>
    rw [star,ih j f]
    cases j with
    | zero => simp [half,star_zero]
    | succ j =>
      simp only [List.length_cons,Nat.succ.injEq]
      rw [ih j (fun s => f (x :: s)),half,Nat.add_comm]

theorem star_half (L : List α) (j : Nat) (f : List α → Nat) :
    star L (fun i s => if i+j=L.length then f s else 0) = half j L f := by
  rw [← star_length]
  apply star_ext
  intro i s h
  simp only [← h,Nat.add_right_inj]

private theorem move_end (x : α) (L : List α) (C : List (α × α)) (r : Nat)
    (f : Nat → List α → Nat) (sym : ∀ i, Symmetric (f i)) :
    star L (fun i s => pairSum C (fun z => f (i+r) (x :: (s++z)))) =
    star L (fun i s => pairSum C (fun z => f (i+r) (s ++ x :: z))) := by
  apply star_ext
  intro i s _
  apply congrArg (pairSum C)
  funext z
  exact sym _ _ _ List.perm_middle.symm

/-- Separate edges into loops at the selected vertex, edges with one
selected end, and edges that remain intact. Loops retain both choices
even when their labels coincide. -/
theorem peel (p : α → Bool) (E : List (α × α)) :
    ∃ (C : List (α × α)) (L : List α) (r : Nat),
      ((ends E).filter (fun x => !p x)).Perm (L ++ ends C) ∧
      ((ends E).filter p).length = 2*r + L.length ∧
      ∀ f : Nat → List α → Nat, (∀ i, Symmetric (f i)) →
        pairSum E (fun s => f (s.filter p).length (s.filter fun x => !p x)) =
          2^r * star L (fun i s => pairSum C (fun z => f (i+r) (s++z))) := by
  induction E with
  | nil =>
    refine ⟨[],[],0,.rfl,rfl,?_⟩
    intro f _
    simp [pairSum,star]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨C,L,r,perm,len,count⟩ := ih
    have mark (a : α) (pa : p a = true) (f : Nat → List α → Nat)
        (sym : ∀ i, Symmetric (f i)) :
        pairSum es (fun s => f ((a::s).filter p).length ((a::s).filter fun u => !p u)) =
          2^r * star L (fun i s => pairSum C (fun z => f (i+r+1) (s++z))) := by
      simp only [List.filter_cons,pa,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
        List.length_cons]
      exact count (fun i s => f (i+1) s) (fun i => sym (i+1))
    have keep (a : α) (pa : p a = false) (f : Nat → List α → Nat)
        (sym : ∀ i, Symmetric (f i)) :
        pairSum es (fun s => f ((a::s).filter p).length ((a::s).filter fun u => !p u)) =
          2^r * star L (fun i s => pairSum C (fun z => f (i+r) (a :: (s++z)))) := by
      simp only [List.filter_cons,pa,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      exact count (fun i s => f i (a :: s)) (fun i => (sym i).cons a)
    cases px : p x <;> cases py : p y
    · refine ⟨(x,y) :: C,L,r,?_,?_,?_⟩
      · simp only [ends,List.filter_cons,px,py,Bool.not_false,ite_true]
        exact ((perm.cons y).cons x).trans
          (((List.perm_middle (a := y) (l₁ := L) (l₂ := ends C)).symm.cons x).trans
            List.perm_middle.symm)
      · simp [ends,px,py,len]
      intro f sym
      rw [pairSum,keep x px f sym,keep y py f sym,move_end x L C r f sym,move_end y L C r f sym]
      rw [← Nat.mul_add,← star_add]
      simp only [pairSum]
    · refine ⟨C,x :: L,r,?_,?_,?_⟩
      · simpa only [ends,List.filter_cons,px,py,Bool.not_false,Bool.not_true,ite_true,
          Bool.false_eq_true,ite_false,List.cons_append] using perm.cons x
      · simp [ends,px,py,len,Nat.add_assoc]
      intro f sym
      rw [pairSum,keep x px f sym,mark y py f sym,star,Nat.mul_add,Nat.add_comm]
      simp only [List.cons_append,Nat.add_right_comm _ r 1]
    · refine ⟨C,y :: L,r,?_,?_,?_⟩
      · simpa only [ends,List.filter_cons,px,py,Bool.not_false,Bool.not_true,ite_true,
          Bool.false_eq_true,ite_false,List.cons_append] using perm.cons y
      · simp [ends,px,py,len,Nat.add_assoc]
      intro f sym
      rw [pairSum,mark x px f sym,keep y py f sym,star,Nat.mul_add]
      simp only [List.cons_append,Nat.add_right_comm _ r 1]
    · refine ⟨C,L,r+1,?_,?_,?_⟩
      · simpa [ends,px,py] using perm
      · simp [ends,px,py,len]; omega
      intro f sym
      rw [pairSum,mark x px f sym,mark y py f sym,Nat.pow_succ,Nat.mul_assoc]
      simp only [Nat.add_assoc,Nat.two_mul,Nat.mul_add]

end Spanning.Euler
