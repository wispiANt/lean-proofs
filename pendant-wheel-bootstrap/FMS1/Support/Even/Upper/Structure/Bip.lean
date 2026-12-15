module

public import FMS1.Support.Even.Upper.Structure.Nbr
import all FMS1.Support.Even.Upper.Structure.Nbr
public import FMS1.Support.Even.Upper.Structure.CycCross
import all FMS1.Support.Even.Upper.Structure.CycCross
public import FMS1.Support.Even.Upper.Structure.OffCross
import all FMS1.Support.Even.Upper.Structure.OffCross

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/Bip.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.bip`: a stable connected graph with a `k`-cycle contains a spanning complete bipartite graph

`S` connected, `C_k`-stable, even `k ≥ 4`, at least `k+1` vertices, `c` an injective `k`-cycle. There is
a side function `s : V → Bool` such that any two distinct vertices on different sides are adjacent, and
each side has at least `k/2` vertices. (Side of `c_i`: parity of `i`; side of an off-cycle vertex `u`:
opposite to the parity of the index of a neighbour of `u` on the cycle (`evs.nbr`). Cross pairs:
`evs.cyc_cross`, `evs.two`, `evs.off_cross`.)
-/

namespace Cycbp

universe u

theorem cyc_val_eq {V : Type u} {k : ℕ} (hk : 0 < k) (c : Fin k → V) (i : Fin k) :
    cyc hk c (i.val : ℤ) = c i := by
  unfold cyc
  congr 1
  apply Fin.ext
  have := cv_of_lt hk (x := (i.val : ℤ)) (by omega) (by exact_mod_cast i.2)
  exact_mod_cast this

theorem stable_bip {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) :
    ∃ s : V → Bool, (∀ x y, x ≠ y → s x ≠ s y → S.Adj x y) ∧
      ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card := by
  classical
  -- an off-cycle vertex and its neighbour on the cycle
  have hoff : ∃ v, Off c v := by
    by_contra h
    push Not at h
    have hs : Function.Surjective c := fun v => by
      have hv := h v
      simp only [Off, not_forall, not_not] at hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, hi⟩
    have := Fintype.card_le_of_surjective c hs
    simp at this
    omega
  obtain ⟨x0, hx0⟩ := hoff
  obtain ⟨a0, ha0⟩ := stable_off_adj_cyc hk hk4 hst hconn hc hcyc hx0
  -- index function
  let p : V → ℤ := fun v =>
    if h : ∃ i, c i = v then ((Classical.choose h).val : ℤ)
    else if h' : ∃ j, S.Adj v (cyc hk c j) then Classical.choose h' + 1 else 0
  have pcyc : ∀ i : Fin k, p (c i) = (i.val : ℤ) := by
    intro i
    have h : ∃ i', c i' = c i := ⟨i, rfl⟩
    simp only [p, dif_pos h]
    rw [hc (Classical.choose_spec h)]
  have poff : ∀ v, Off c v → S.Adj v (cyc hk c (p v - 1)) := by
    intro v hv
    have h : ¬ ∃ i, c i = v := fun ⟨i, hi⟩ => hv i hi
    have h' := stable_off_adj_cyc hk hk4 hst hconn hc hcyc hv
    simp only [p, dif_neg h, dif_pos h', add_sub_cancel_right]
    exact Classical.choose_spec h'
  have cycp : ∀ v, ¬ Off c v → cyc hk c (p v) = v := by
    intro v hv
    simp only [Off, not_forall, not_not] at hv
    obtain ⟨i, rfl⟩ := hv
    rw [pcyc, cyc_val_eq]
  let s : V → Bool := fun v => decide (Even (p v))
  refine ⟨s, ?_, ?_⟩
  · intro x y hxy hs
    have hodd : Odd (p x - p y) := by
      simp only [s, ne_eq, decide_eq_decide] at hs
      rcases Int.even_or_odd (p x) with h1 | h1 <;> rcases Int.even_or_odd (p y) with h2 | h2
      · exact absurd (iff_of_true h1 h2) hs
      · exact h1.sub_odd h2
      · exact h1.sub_even h2
      · exact absurd (iff_of_false (Int.not_even_iff_odd.mpr h1) (Int.not_even_iff_odd.mpr h2)) hs
    by_cases hx : Off c x <;> by_cases hy : Off c y
    · exact stable_off_cross hk hk4 heven hst hc hcyc hx hy hxy (poff y hy) (poff x hx)
        (by rw [show p x - 1 - (p y - 1) = p x - p y by ring]; exact hodd)
    · have := stable_two hk hk4 heven hst hc hcyc hx (poff x hx) (i := p y)
        (by
          rw [show p y - (p x - 1) = -(p x - p y) + 1 by ring]
          exact (hodd.neg).add_one)
      rwa [cycp y hy] at this
    · have := stable_two hk hk4 heven hst hc hcyc hy (poff y hy) (i := p x)
        (by
          rw [show p x - (p y - 1) = (p x - p y) + 1 by ring]
          exact hodd.add_one)
      rw [cycp x hx] at this
      exact this.symm
    · have := stable_cyc_cross hk hk4 heven hst hc hcyc hx0 ha0 hodd
      rwa [cycp x hx, cycp y hy] at this
  · intro b
    obtain ⟨m, hm⟩ := heven
    let g : Fin m → {v // s v = b} := fun t =>
      ⟨c ⟨2 * t.val + (if b then 0 else 1), by
          have := t.2
          split <;> omega⟩, by
        simp only [s, pcyc]
        cases b
        · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
          rw [Int.not_even_iff_odd]
          exact ⟨t.val, by push_cast; ring⟩
        · simp only [ite_true, decide_eq_true_eq]
          exact ⟨t.val, by push_cast; ring⟩⟩
    have hg : Function.Injective g := by
      intro t1 t2 e
      simp only [g, Subtype.mk.injEq] at e
      have := hc e
      simp only [Fin.mk.injEq] at this
      apply Fin.ext
      omega
    have := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin, Fintype.card_subtype] at this
    omega

end Cycbp
