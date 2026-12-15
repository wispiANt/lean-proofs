module

public import BollobasScott.RankFourFull.Savings
public import BollobasScott.RankFourFull.Construction

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

/-- The possible spin sums of a core on at most two vertices. -/
def smallRow (h : ℕ) (S : ℝ) :=
  h = 0 ∧ S = 0 ∨ h = 1 ∧ (S = -1 ∨ S = 1) ∨
    h = 2 ∧ (S = -2 ∨ S = 0 ∨ S = 2)

def rowQ (h : ℕ) (S : ℝ) := (S^2-h)/2

def rowMean (h : ℕ) (S t : ℝ) (f : ℝ → ℝ) :=
  (price t * ((1+rowQ h S+S)*f t) + price (-t) * ((1+rowQ h S-S)*f (-t)))/2

def rowAdjust (h : ℕ) (S t : ℝ) :=
  (if h = 2 then (26:ℝ)/100 else 0) * (rowQ h S - tilt t^2) -
  (if h = 2 then (186:ℝ)/100 else if h = 1 then 27/10 else 0) *
    (S*tilt t + h*tilt t^2)

def slope (j k : ℕ) : ℝ := ((72:ℝ)*j-125)/53+k
def penalty (h j k : ℕ) (S : ℝ) : ℝ :=
  if h = 0 then 0 else
    if h = 2 ∧ j = 2 ∧ k = 1 then (if S = 0 then 16/5 else 6)
    else (h:ℝ)-1+h*slope j k

/-- Real scalar obligations for the finite graph proof. Each row is
evaluated at the signed shift. The branch proof may orient by t ≥ 0. -/
structure ScalarChecks : Prop where
  low : ∀ t : ℝ, |t| < 1 → 16/5 * tilt t^2 ≤ premium t
  fast : ∀ t : ℝ, |t| < 1 → price t * (1-Full.fast t) ≤ 1
  multi : ∀ (h j k : ℕ) (S t : ℝ), smallRow h S → 2 ≤ j → j+h ≤ 4 → k ≤ 1 →
    |t| < 1 → rowMean h S t (ordinaryCost j k) ≤
      1 + premium t + (rowQ h S - slope j k * S * tilt t - penalty h j k S * tilt t^2)
  witness : ∀ (h j : ℕ) (S t : ℝ), smallRow h S → 2 ≤ j → j+h ≤ 4 → |t| < 1 →
    saving (tilt t^2) (premium t) ≤
      1 + premium t - rowMean h S t (markedCost j) + rowAdjust h S t

omit [Fintype V] [DecidableEq V] in
lemma spin_sign (i : V) (s : State V) : spin i s = -1 ∨ spin i s = 1 := by
  unfold spin; split <;> simp

omit [Fintype V] in
lemma small_core (size : a.card ≤ 2) (s : State V) :
    smallRow a.card (spinSum a s) ∧ hubFactor a s = 1+pairSum a s+spinSum a s ∧
    hubFactor a (reverse s) = 1+pairSum a s-spinSum a s := by
  rcases (show a.card = 0 ∨ a.card = 1 ∨ a.card = 2 by omega) with c|c|c
  · rw [card_eq_zero.mp c]
    norm_num [smallRow,spinSum,hubFactor,pairSum]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp c
    rcases spin_sign i s with eq|eq <;>
      norm_num [smallRow,spinSum,hubFactor,pairSum,reverse_spin,eq]
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp c
  rcases spin_sign i s with hi|hi <;> rcases spin_sign j s with hj|hj <;>
    norm_num [smallRow,spinSum,hubFactor,pairSum,ij,reverse_spin,hi,hj]

def priced (x : State V → ℝ) (a : Finset V) (f : ℝ → ℝ) (s : State V) :=
  price (x s) * (hubFactor a s * f (x s))

omit [Fintype V] in
lemma priced_row (odd : ∀ s, x (reverse s) = -x s) (size : a.card ≤ 2)
    (f : ℝ → ℝ) (s : State V) :
    (priced x a f s + priced x a f (reverse s))/2 =
      rowMean a.card (spinSum a s) (x s) f := by
  obtain ⟨_,p,q⟩ := small_core size s
  rw [priced,priced,odd,p,q]
  rfl

end
end BollobasScott.RankFour.Full
