module

public import Green24.Pairs

@[expose] public section

namespace Green24

theorem cut_length {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter fun x => !(f x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

/-- Peel the minimum row and the maximum column. Each layer
uses distinct target values. The remaining rectangle need not be full. -/
theorem chains (A B W : List Int) (P : List Copy) (nd : P.Nodup)
    (ok : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ B ∧ weight p ∈ W)
    (t : Nat) (ha : t ≤ A.length) (hb : t ≤ B.length) :
    P.length ≤ t * W.length + (A.length-t)*(B.length-t) := by
  induction t generalizing A B P with
  | zero =>
    have bd := lengthBound (Q := rect A B) nd fun p h =>
      mem_rect.mpr ⟨(ok p h).1,(ok p h).2.1⟩
    simpa using bd
  | succ t ih =>
    have an := List.ne_nil_of_length_pos (show 0 < A.length by omega)
    have bn := List.ne_nil_of_length_pos (show 0 < B.length by omega)
    let lo := A.min an
    let hi := B.max bn
    let edge (p : Copy) := decide (p.1 = lo ∨ p.2 = hi)
    have layer : (P.filter edge).length ≤ W.length := by
      apply mapBound (nd.filter _) weight
      · exact fun p h => (ok _ (List.mem_filter.mp h).1).2.2
      intro p hp q hq eq
      obtain ⟨a,e⟩ := List.mem_filter.mp hp
      obtain ⟨b,f⟩ := List.mem_filter.mp hq
      have pa : lo ≤ p.1 := List.min_le_of_mem (ok _ a).1
      have pb : p.2 ≤ hi := List.le_max_of_mem (ok _ a).2.1
      have qa : lo ≤ q.1 := List.min_le_of_mem (ok _ b).1
      have qb : q.2 ≤ hi := List.le_max_of_mem (ok _ b).2.1
      have := of_decide_eq_true e
      have := of_decide_eq_true f
      unfold weight at eq
      exact Prod.ext (by omega) (by omega)
    have al : (A.erase lo).length = A.length - 1 := List.length_erase_of_mem (List.min_mem an)
    have bl : (B.erase hi).length = B.length - 1 := List.length_erase_of_mem (List.max_mem bn)
    have inner := ih (A.erase lo) (B.erase hi) (P.filter fun p => !(edge p))
      (nd.filter _) (by
        intro p hp
        obtain ⟨a,b⟩ := List.mem_filter.mp hp
        simp [edge] at b
        obtain ⟨u,v,w⟩ := ok _ a
        exact ⟨(List.mem_erase_of_ne b.1).mpr u,(List.mem_erase_of_ne b.2).mpr v,w⟩)
      (by omega) (by omega)
    rw [al,bl,show A.length-1-t = A.length-(t+1) by omega,
      show B.length-1-t = B.length-(t+1) by omega] at inner
    have := cut_length P edge
    rw [Nat.succ_mul]
    omega

/-- Integer kernel in an unsorted form. Clipping the number of layers
at the shorter side automatically handles all three wide-side regions. -/
def smaller (a b : Nat) := a - (a-b)
theorem smaller_eq (a b : Nat) : smaller a b = min a b := by unfold smaller; omega

def depth (a b w : Nat) := smaller (smaller a b) ((a+b-w)/2)
def kernel (a b w : Nat) :=
  let t := depth a b w
  t*w + (a-t)*(b-t)

theorem kernel_cap {A B W : List Int} {P : List Copy} (nd : P.Nodup)
    (ok : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ B ∧ weight p ∈ W) :
    P.length ≤ kernel A.length B.length W.length :=
  chains A B W P nd ok _ (by unfold depth smaller; omega) (by unfold depth smaller; omega)

theorem kernel_loss (a b w : Nat) (h₁ : a ≤ b+w) (h₂ : b ≤ a+w) :
    kernel a b w + (a+b-w)*(a+b-w)/4 = a*b := by
  let t := (a+b-w)/2
  have dt : depth a b w = t := by unfold depth smaller t; omega
  unfold kernel
  rw [dt]
  dsimp only
  by_cases h : a+b ≤ w
  · have z : t = 0 := by unfold t; omega
    rw [Nat.sub_eq_zero_of_le h,z]
    simp
  have ha : t ≤ a := by unfold t; omega
  have hb : t ≤ b := by unfold t; omega
  have e : (a-t)*(b-t)+t*(a+b) = a*b+t*t := by
    have : a = (a-t)+t := by omega
    have : b = (b-t)+t := by omega
    grind
  have z : a+b = w+2*t ∨ a+b = w+2*t+1 := by unfold t; omega
  rcases z with z|z
  · have sq : (a+b-w)*(a+b-w) = 4*(t*t) := by
      rw [show a+b-w = 2*t by omega]; grind
    rw [sq]
    rw [z,show t*(w+2*t) = t*w+2*(t*t) by grind] at e
    omega
  · have sq : (a+b-w)*(a+b-w) = 4*(t*t+t)+1 := by
      rw [show a+b-w = 2*t+1 by omega]; grind
    rw [sq]
    rw [z,show t*(w+2*t+1) = t*w+2*(t*t)+t by grind] at e
    omega

theorem kernel_wide_left (a b w : Nat) (h : b+w ≤ a) :
    kernel a b w = b*w := by
  unfold kernel
  rw [show depth a b w = b by unfold depth smaller; omega]
  simp

theorem kernel_wide_right (a b w : Nat) (h : a+w ≤ b) :
    kernel a b w = a*w := by
  unfold kernel
  rw [show depth a b w = a by unfold depth smaller; omega]
  simp

theorem slot_kernel {B U V W : List Int} {P : List Copy} (D : Data B U V P)
    {e i j : Int} (ij : i = (j+e)%3) (toW : ∀ p ∈ Slice P e, weight p ∈ W) :
    (slot P e j).length ≤ kernel (size B i) (size B j) W.length := by
  apply kernel_cap ((D.np.filter _).filter _)
  intro p h
  obtain ⟨a,b⟩ := slot_mem D ij h
  exact ⟨a,b,toW p (in_row.mp h).1⟩

end Green24
