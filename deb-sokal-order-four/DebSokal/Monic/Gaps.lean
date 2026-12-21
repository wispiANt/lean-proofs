module

public import DebSokal.Monic.Pairs

/-!
# Extending the local hypothesis to arbitrary triples

With ordered columns fixed, triangular support detects vanishing. The pair identities
reduce the remaining triples to the assumed consecutive-row case.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel
variable {s : Data} {i j k a b c : ℕ}

lemma vanishes (s : Data) (p : i < j) (q : j < k) (r : a < b) (t : b < c)
    (u : ¬(i ≤ a ∧ j ≤ b ∧ k ≤ c)) :
    minor s i j k a b c = 0 := by
  unfold minor det
  by_cases x : i ≤ a
  · by_cases y : j ≤ b
    · rw [zero s (show a < k by omega),zero s (show b < k by omega),zero s (show c < k by omega)]
      ring
    rw [zero s (show a < j by omega),zero s (show b < j by omega),
      zero s (show a < k by omega),zero s (show b < k by omega)]
    ring
  rw [zero s (show a < i by omega),zero s (show a < j by omega),zero s (show a < k by omega)]
  ring

lemma complete (hs : Local s) (p : i < j) (q : j < k) (r : a < b) (t : b < c) :
    0 ≤ minor s i j k a b c ∧ (i ≤ a → j ≤ b → k ≤ c → 0 < minor s i j k a b c) := by
  suffices ∀ d, ∀ a b c : ℕ, a < b → b < c → c-a ≤ d →
      0 ≤ minor s i j k a b c ∧ (i ≤ a → j ≤ b → k ≤ c → 0 < minor s i j k a b c) from
    this (c-a) a b c r t le_rfl
  intro d
  induction d with
  | zero => intros;omega
  | succ d ih =>
    intro x y z a₁ a₂ span
    by_cases e : i ≤ x ∧ j ≤ y ∧ k ≤ z
    · obtain ⟨u,v,w⟩ := e
      suffices 0 < minor s i j k x y z from ⟨this.le,fun _ _ _ => this⟩
      by_cases g : y+1 < z
      · have hl := ih x y (y+1) a₁ (by omega) (by omega)
        have hr := ih y (y+1) z (by omega) g (by omega)
        apply pos_of_mul_pos_left _ (pair_pos hs p (show y < y+1 by omega)
          (show i ≤ y by omega) (by omega)).le
        rw [splice]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hl.1 (pair_nn hs p a₂))
          (mul_pos (pair_pos hs p a₁ u v) (hr.2 (by omega) (by omega) w))
      by_cases f : x+1 < y
      · have hl := ih x (x+1) y (by omega) f (by omega)
        have hr := ih (x+1) y z f a₂ (by omega)
        apply pos_of_mul_pos_left _ (pair_pos hs p f (by omega) v).le
        rw [splice']
        exact add_pos_of_nonneg_of_pos (mul_nonneg hl.1 (pair_nn hs p a₂))
          (mul_pos (pair_pos hs p a₁ u v) (hr.2 (by omega) v w))
      rw [show z=x+2 by omega,show y=x+1 by omega]
      exact (hs x).2 _ _ _ (by omega) (by omega) (by omega) (by omega)
    exact ⟨(vanishes s p q a₁ a₂ e).ge, fun x y z => (e ⟨x,y,z⟩).elim⟩

end DebSokal.Three.Gen
