module

public import DebSokal.Reversed.SmallIncrements
public import DebSokal.Reversed.ReciprocalRoots

/-!
# Handling increments above eight

For a list of length `n`, the inequality `(n + 1) * t ≤ a - 1` allows the four terms to be
regrouped into two weighted pairs and nonnegative remainders. Under the regularity
hypothesis a large increment forces the earlier weight bounds needed for the reciprocal
sum.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (row family)

def Ten : Prop := ∀ l : List ℝ, (∀ a ∈ l, 0 < a) →
  Positive ((((l.length:ℝ)+1) • eval (frame l) D10) + eval (frame l) D01)
def Twenty : Prop := ∀ l : List ℝ, (∀ a ∈ l, 0 < a) →
  (l.map (fun a => a⁻¹)).sum ≤ (l.length:ℝ) →
  Positive ((((l.length:ℝ)+1) • eval (frame l) D20) + eval (frame l) D11)

lemma high (h10 : Propagates tab10) (h20 : Propagates tab20)
    (p : Ten) (q : Twenty) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    (hs : (l.map (fun a => a⁻¹)).sum ≤ (l.length:ℝ))
    {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hu : ((l.length:ℝ)+1)*t ≤ a-1) :
    Strong l.length (combination l a t) := by
  have hD : Good (eval (frame l) D10) := run_good short10 tiny1 h10 pass10 l hl
  have hF : Good (eval (frame l) D20) := run_good short20 tiny2 h20 pass20 l hl
  intro i j k m z u v w r
  have b := certified l hl i j k m z u v w r
  have d := hD i j k m u.le v.le w.le
  have f := hF i j k m u.le v.le w.le
  have e := (p l hl).good i j k m u.le v.le w.le
  have g := (q l hl hs).good i j k m u.le v.le w.le
  simp only [combination,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e g ⊢
  have x := sub_nonneg.mpr hu
  have y := sub_nonneg.mpr ha
  linarith only [b,mul_nonneg ht e,mul_nonneg x d,
    mul_nonneg y (mul_nonneg ht g),mul_nonneg y (mul_nonneg x f)]

def Regular (s : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ s n ∧ 0 ≤ s (n+1)-s n ∧
    ((n:ℝ)+1)*(s (n+1)-s n) ≤ s n-1

lemma history {s : ℕ → ℝ} (hs : Regular s) {n : ℕ}
    (h : 8 < s (n+1)-s n) : ∀ i, i < n → 2*(i:ℝ)+1 ≤ s i := by
  suffices ∀ k : ℕ, 2*((k:ℝ)+1) ≤ s k-1 → ∀ i, i ≤ k → 2*(i:ℝ)+1 ≤ s i by
    have hn := (hs n).2.2
    have e := mul_le_mul_of_nonneg_left (show 2 ≤ s (n+1)-s n by linarith)
      (by positivity : 0 ≤ (n:ℝ)+1)
    exact fun i hi => this n (by linarith only [e,hn]) i hi.le
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [show i=0 by omega,Nat.cast_zero,mul_zero,zero_add]
    exact (hs 0).1
  | succ k ih =>
    intro t i hi
    rcases hi.eq_or_lt with rfl|u
    · linarith
    have e := (hs k).2.2
    rw [Nat.cast_succ] at t
    apply ih _ i (by omega)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+2)
    linarith only [e,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (k:ℝ)+1)]

end DebSokal.Four
