module

public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler
variable {α : Type}

theorem pairSum_append (E F : List (α × α)) (f : List α → Nat) :
    pairSum (E ++ F) f = pairSum E (fun s => pairSum F (fun r => f (s++r))) := by
  induction E generalizing f with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp only [List.cons_append,pairSum,ih]

theorem ends_append (E F : List (α × α)) : ends (E ++ F) = ends E ++ ends F := by
  induction E with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp [ends,ih]

theorem pairSum_const (E : List (α × α)) (a : Nat) :
    pairSum E (fun _ => a) = 2^E.length*a := by
  induction E with
  | nil => simp [pairSum]
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp only [pairSum,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]

theorem half_const {L : List α} {h : Nat} (len : L.length = 2*h) (a : Nat) :
    half h L (fun _ => a) = central h*a := by
  induction a with
  | zero =>
    suffices aux : ∀ (L : List α) j, half j L (fun _ => 0) = 0 by
      rw [aux,Nat.mul_zero]
    intro l
    induction l with
    | nil => intro j; cases j <;> simp [half]
    | cons x l ih => intro j; cases j <;> simp [half,ih]
  | succ a ih =>
    rw [half_add h L (fun _ => a) (fun _ => 1),ih,half_one len,Nat.mul_succ]

theorem Symmetric.remain {f : List α → Nat} (sym : Symmetric f) (E : List (α × α)) :
    Symmetric (fun s => pairSum E (fun r => f (s++r))) := by
  intro s t p
  have eq : (fun r => f (s++r)) = (fun r => f (t++r)) := by
    funext r
    exact sym _ _ (p.append_right r)
  exact congrArg (pairSum E) eq

theorem central_ratio {j h : Nat} (le : j ≤ h) : central h * 4^j ≤ central j * 4^h := by
  induction h with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact Nat.le_refl _
  | succ h ih =>
    by_cases eq : j = h+1
    · simp [eq]
    have step : central (h+1) ≤ central h * 4 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < h+1 by omega)
      rw [central_succ,Nat.mul_comm (central h),← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_right 4 (ih (by omega))
    rw [Nat.pow_succ,Nat.mul_comm (4^h),← Nat.mul_assoc]
    calc
      _ ≤ central h * 4 * 4^j := Nat.mul_le_mul_right _ step
      _ = central h * 4^j * 4 := by rw [Nat.mul_right_comm]
      _ ≤ _ := by rwa [Nat.mul_right_comm (central j) (4^h) 4] at this

end Spanning.Euler
