module

public import LST.Reverse
public import LST.Reduction

@[expose] public section

namespace LST
open Finset

def ShiftedInterior : Prop :=
  ∀ (n t r : ℕ) (p : ℝ), 2 ≤ t → t < n → 0 < p → p < 1/2 → Wins p t r →
  ∀ A B : Family n, A.Nonempty → B.Nonempty → Increasing A → Increasing B →
    Shifted A → Shifted B → Cross t A B →
    μ p A * μ p B ≤ G p t r ^ 2 ∧
    (μ p A * μ p B = G p t r ^ 2 → ∃ j, Wins p t j ∧ Common t j A B)

theorem shift_nonempty {n : ℕ} {A : Family n} (h : A.Nonempty) (i j : Fin n) :
    (shift i j A).Nonempty := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_, (route_bij i j A).1 ha⟩

theorem reduce_shifted (core : ShiftedInterior) : MainStatement := by
  apply reduce_main
  intro n t r p ht hn hp hq hr A B an bn ha hb h
  let P : Family n → Family n → Prop := fun C D =>
    C.Nonempty → D.Nonempty → μ p C * μ p D ≤ G p t r ^ 2 ∧
    (μ p C * μ p D = G p t r ^ 2 → ∃ j, Wins p t j ∧ Common t j C D)
  suffices P A B from this an bn
  refine shift_induction P ?_ ?_ ha hb h
  · exact fun C D hc hd hcd sc sd cn dn =>
      core n t r p ht hn hp hq hr C D cn dn hc hd sc sd hcd
  · intro C D hc hd hcd i j hij ih cn dn
    obtain ⟨bound,eq⟩ := ih (shift_nonempty cn i j) (shift_nonempty dn i j)
    rw [shift_measure,shift_measure] at bound eq
    refine ⟨bound,fun e => ?_⟩
    obtain ⟨k,hk,ex⟩ := eq e
    exact ⟨k,hk,reverse_shift ht hij hc hd hcd ex⟩
end LST
