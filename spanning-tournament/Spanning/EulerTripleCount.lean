module

public import Spanning.EulerForestCount
public import Spanning.EulerTriple
public import Spanning.EulerPair

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β γ : Type} {loc : α → β} {X : List β} {E I : List (α × α)}
  {u L k : Nat}

private theorem scale_pairSum (E : List (α × α)) (f : List α → List α → Nat) (g : List α → Nat) (a b : Nat)
    (le : ∀ s, pairSum I (f s) * a ≤ g s * b) :
    pairSum E (fun s => pairSum I (f s)) * a ≤ pairSum E g * b := by
  induction E generalizing f g with
  | nil => exact le []
  | cons pair E ih =>
    obtain ⟨x,y⟩ := pair
    rw [pairSum,pairSum,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add
      (ih (fun t => f (x :: t)) (fun s => g (x :: s)) (fun s => le (x :: s)))
      (ih (fun t => f (y :: t)) (fun s => g (y :: s)) (fun s => le (y :: s)))

private theorem triple_exponents {r m B : Nat} (hk : 3 ≤ k) (low : L ≤ k-1)
    (count : 3*(2*k-4-L)+u ≤ r) (bound : B^2 * 2^r ≤ 4^(k-1-L + m)) :
    B * 2^(3*(k-2)/2) ≤ 2^(m + min 2 (3-u)) := by
  have sq : (B * 2^(3*(k-2)/2))^2 ≤ (2^(m + min 2 (3-u)))^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) (show 0 < 2 by decide))
    rw [Nat.mul_pow, Nat.mul_right_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
    rw [show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
        ← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge sq (Nat.pow_lt_pow_left gt (by decide)))

/-- On a triple, prescribed internal counts save up to two bits.
The external selections need only be counted once each, regardless
of how many internal completions contribute. -/
theorem triple_count (real : α → Prop) (label : α → γ) (permanent : γ → Prop)
    (si : SimpleInternal loc X I) (nd : X.Nodup) (three : X.length = 3)
    (missing : 3 ≤ I.length + u) (low : L ≤ k-1) (hk : 3 ≤ k) (ne : (ends E).Nodup)
    (count : 3*(2*k-4-L)+u ≤ ((ends E).filter fun x => decide (real x)).length)
    (f : List α → List α → Nat) (small : ∀ s t, f s t ≤ 1)
    (fixed : ∀ s, FixedCounts loc X (f s))
    (fail : ∀ s t, Triple.Selects E s → 0 < f s t →
      Triple.Failure real label permanent E (k-1-L) s) :
    pairSum E (fun s => pairSum I (f s)) * 2^(3*(k-2)/2) ≤ 2^(E.length+I.length) := by
  let g (s) := if ∃ t, 0 < f s t then 1 else 0
  have ext := triple_bound real label permanent E ne (k-1-L) g (by
    intro s _
    unfold g
    split <;> omega) (by
    intro s sel pos
    unfold g at pos
    split at pos
    · next e =>
      obtain ⟨t,ht⟩ := e
      exact fail s t sel ht
    omega)
  have bound := triple_exponents hk low count ext
  have int := scale_pairSum (I := I) E f g (2^min 2 (3-u)) (2^I.length) (by
    intro s
    unfold g
    split
    · rw [Nat.one_mul]
      exact si.triple_bound nd three missing (small s) (fixed s)
    next none =>
      have eq : f s = fun _ => 0 := funext fun t => Nat.eq_zero_of_not_pos fun h => none ⟨t,h⟩
      simp [eq,pairSum_const])
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := min 2 (3-u)) (show 0 < 2 by decide))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ int)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
  exact Nat.le_refl _

end Spanning.Euler
