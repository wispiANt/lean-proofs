module

public import DebSokal.OrderFour.Adjacent

/-!
# From consecutive quadruples to arbitrary rows

Induct on the distance between the outer rows, holding all four columns fixed. Choose a
gap and use the corresponding insertion identity with a positive three-row pivot. Together
with the zero cases this proves the exact support criterion.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Join
open Triangles
variable {M : Array2} {j : Fin 4 → ℕ}

lemma fill (hu : ∀ i k, i < k → M i k = 0) (ht : Exact M 3)
    (h : Adjacent M) (hj : StrictMono j) (s : ℕ) :
    ∀ a b c d, a < b → b < c → c < d → d-a ≤ s →
    0 ≤ quad M j a b c d ∧
      (j 0 ≤ a → j 1 ≤ b → j 2 ≤ c → j 3 ≤ d → 0 < quad M j a b c d) := by
  induction s with
  | zero => intros;omega
  | succ s ih =>
    intro a b c d x y z span
    by_cases e : j 0 ≤ a ∧ j 1 ≤ b ∧ j 2 ≤ c ∧ j 3 ≤ d
    · obtain ⟨u,v,w,r⟩ := e
      suffices 0 < quad M j a b c d from ⟨this.le,fun _ _ _ _ => this⟩
      have p := (pivot ht hj x y).2 u v w
      have q := (pivot ht hj y z).1
      by_cases g : c+1 < d
      · have l := ih a b c (c+1) x y (by omega) (by omega)
        have t := ih b c (c+1) d y (by omega) g (by omega)
        have k := (pivot ht hj y (Nat.lt_succ_self c)).2 (by omega) (by omega) (by omega)
        apply pos_of_mul_pos_left _ k.le
        rw [third]
        exact add_pos_of_nonneg_of_pos (mul_nonneg l.1 q)
          (mul_pos p (t.2 (by omega) (by omega) (by omega) r))
      by_cases g : b+1 < c
      · have l := ih a b (b+1) c x (by omega) g (by omega)
        have t := ih b (b+1) c d (by omega) g z (by omega)
        have k := (pivot ht hj (Nat.lt_succ_self b) g).2 (by omega) (by omega) w
        apply pos_of_mul_pos_left _ k.le
        rw [middle]
        exact add_pos_of_nonneg_of_pos (mul_nonneg l.1 q)
          (mul_pos p (t.2 (by omega) (by omega) w r))
      by_cases g : a+1 < b
      · have l := ih a (a+1) b c (by omega) g y (by omega)
        have t := ih (a+1) b c d g y z (by omega)
        have k := (pivot ht hj g y).2 (by omega) v w
        apply pos_of_mul_pos_left _ k.le
        rw [first]
        exact add_pos_of_nonneg_of_pos (mul_nonneg l.1 q)
          (mul_pos p (t.2 (by omega) v w r))
      rw [show b=a+1 by omega,show c=a+2 by omega,show d=a+3 by omega]
      exact start h hj u (by omega) (by omega) (by omega)
    exact ⟨(vanish hu hj x y z e).ge,fun u v w r => (e ⟨u,v,w,r⟩).elim⟩

theorem arbitrary (hu : ∀ i k, i < k → M i k = 0) (ht : Exact M 3)
    (h : Adjacent M) : Exact M 4 := by
  intro r c hr hc
  have e : r = ![r 0,r 1,r 2,r 3] := by
    funext i
    revert i
    simp only [Fin.forall_fin_succ]
    exact ⟨rfl,rfl,rfl,rfl,fun i => i.elim0⟩
  have x := hr (show (0:Fin 4)<1 by decide)
  have y := hr (show (1:Fin 4)<2 by decide)
  have z := hr (show (2:Fin 4)<3 by decide)
  have f := fill hu ht h hc _ _ _ _ _ x y z le_rfl
  rw [e]
  refine ⟨f.1,?_⟩
  constructor
  · intro hp i
    by_contra g
    have b : ¬(c 0 ≤ r 0 ∧ c 1 ≤ r 1 ∧ c 2 ≤ r 2 ∧ c 3 ≤ r 3) := by
      intro a
      apply g
      clear g
      revert i
      simp only [Fin.forall_fin_succ]
      exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,fun i => i.elim0⟩
    exact hp.ne' (vanish hu hc x y z b)
  exact fun t => f.2 (t 0) (t 1) (t 2) (t 3)

end DebSokal.Join
