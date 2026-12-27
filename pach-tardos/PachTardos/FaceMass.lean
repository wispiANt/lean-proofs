module

public import PachTardos.Heights

@[expose] public section

noncomputable section
namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {I J : Finset α} {w : α → ℝ} {A : ℝ}
  {K L k : ℤ} {f g : Face α} {p q : Finset α → ℝ}

/-- Unnormalized core mass at a possibly negative threshold. -/
def cutMass (w : α → ℝ) (I : Finset α) (k : ℤ) := F w I (k+1).toNat
def atom (w : α → ℝ) (I : Finset α) (k : ℤ) :=
  if k < 0 then (0 : ℝ) else total w I k.toNat

omit [DecidableEq α] in
lemma mass_step (w : α → ℝ) (I : Finset α) (k : ℤ) :
    cutMass w I k = cutMass w I (k-1) + atom w I k := by
  unfold cutMass atom
  split
  · rw [show (k+1).toNat = 0 by omega,show (k-1+1).toNat = 0 by omega,add_zero]
  · rw [show (k+1).toNat = k.toNat+1 by omega,show k-1+1 = k by omega,F_succ]

def massL (w : α → ℝ) (I J : Finset α) (A : ℝ) (p : Finset α → ℝ) (f g : Face α) :=
  ∑ Z ∈ J.powerset, p Z * (A*cutMass w I (f Z) + cutMass w I (g Z))
def massR (w : α → ℝ) (I J : Finset α) (A : ℝ) (q : Finset α → ℝ)
    (K : ℤ) (f g : Face α) :=
  ∑ Z ∈ J.powerset, q Z * (A*cutMass w I (K-g Z) + cutMass w I (K-f Z))

def block (J : Finset α) (p : Finset α → ℝ) (f g : Face α) (k : ℤ) :=
  ∑ Z ∈ J.powerset with flat f g k Z, p Z

def Maximal (w : α → ℝ) (I J : Finset α) (A : ℝ) (p q : Finset α → ℝ)
    (K L : ℤ) (f g : Face α) :=
  ∀ f' g', Good J K L f' g' →
    massL w I J A p f' g' * massR w I J A q K f' g' ≤
    massL w I J A p f g * massR w I J A q K f g

omit [DecidableEq α] in
lemma raise_left : massL w I J A p f (raise f g k) =
    massL w I J A p f g + block J p f g k * atom w I (k+1) := by
  unfold massL block
  rw [sum_filter,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : flat f g k Z
  · have h1 := mass_step w I (k+1)
    rw [add_sub_cancel_right] at h1
    simp only [raise,if_pos h,h.2,h1]
    ring
  · simp [raise,h]

omit [DecidableEq α] in
lemma raise_right : massR w I J A q K f (raise f g k) =
    massR w I J A q K f g - block J q f g k * (A*atom w I (K-k)) := by
  unfold massR block
  rw [sum_filter,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : flat f g k Z
  · simp only [raise,if_pos h,h.2,show K-(k+1) = K-k-1 by omega]
    rw [mass_step w I (K-k)]
    ring
  · simp [raise,h]

omit [DecidableEq α] in
lemma lower_left : massL w I J A p (lower f g k) g =
    massL w I J A p f g - block J p f g k * (A*atom w I k) := by
  unfold massL block
  rw [sum_filter,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : flat f g k Z
  · simp only [lower,if_pos h,h.1]
    rw [mass_step w I k]
    ring
  · simp [lower,h]

omit [DecidableEq α] in
lemma lower_right : massR w I J A q K (lower f g k) g =
    massR w I J A q K f g + block J q f g k * atom w I (K-k+1) := by
  unfold massR block
  rw [sum_filter,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : flat f g k Z
  · have h1 := mass_step w I (K-k+1)
    rw [add_sub_cancel_right] at h1
    simp only [lower,if_pos h,h.1,show K-(k-1) = K-k+1 by omega,h1]
    ring
  · simp [lower,h]

theorem changes (h : Good J K L f g) (hs : Shift J f g)
    (ho : Maximal w I J A p q K L f g) (hk : K-L < k) (hl : k < L) :
    let X := massL w I J A p f g
    let Y := massR w I J A q K f g
    let U := block J p f g k
    let V := block J q f g k
    (X + U*atom w I (k+1)) * (Y - V*(A*atom w I (K-k))) ≤ X*Y ∧
    (X - U*(A*atom w I k)) * (Y + V*atom w I (K-k+1)) ≤ X*Y := by
  have h1 := ho _ _ (raise_good h hs hl)
  have h2 := ho _ _ (lower_good h hs hk)
  rw [raise_left,raise_right] at h1
  rw [lower_left,lower_right] at h2
  exact ⟨h1,h2⟩
end PT.Height
