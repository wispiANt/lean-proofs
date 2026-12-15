module

public import FMS1.Cycbp.CyclePend
import all FMS1.Cycbp.CyclePend

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/Nbr.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.nbr`: in a connected `C_k`-stable graph every vertex off a `k`-cycle has a neighbour on it

Induction along a walk from the cycle: if `v` is off the cycle with `v ~ c_j` and `u ~ v`, `u` off the
cycle, then `u, v, c_j, c_{j+1}, …, c_{j+k-3}` is a path on `k` vertices, so `u ~ c_{j+k-3}`.
-/

namespace Cycbp

universe u

/-- The path `u, v, c_j, c_{j+1}, …, c_{j+k-3}`. -/
theorem nbr_push {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {S : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c S) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : S.Adj u v) {j : ℤ} (hvj : S.Adj v (cyc hk c j)) :
    (step k S).Adj u (cyc hk c (j + k - 3)) := by
  have hne : u ≠ v := S.ne_of_adj huv
  let f : ℕ → V := fun t => if t = 0 then u else if t = 1 then v else cyc hk c (j + t - 2)
  have f0 : f 0 = u := rfl
  have f1 : f 1 = v := rfl
  have f2 : ∀ t, 2 ≤ t → f t = cyc hk c (j + t - 2) := fun t ht => by
    simp only [f, show t ≠ 0 by omega, show t ≠ 1 by omega, ite_false]
  have hp : IsPathFn S k f u (cyc hk c (j + k - 3)) :=
    { pos := by omega
      start := f0
      stop := by
        rw [f2 _ (by omega)]
        congr 1
        push_cast [show 1 ≤ k by omega]
        ring
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h1
        · rw [f0, f1]; exact huv
        · rw [f1, f2 2 le_rfl]; simpa using hvj
        · rw [f2 t h1, f2 (t + 1) (by omega)]
          have := hcyc (j + (t : ℤ) - 2)
          rwa [show j + (t : ℤ) - 2 + 1 = j + ((t + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ t₁ = 1 ∨ 2 ≤ t₁) with rfl | rfl | a1 <;>
          rcases (by omega : t₂ = 0 ∨ t₂ = 1 ∨ 2 ≤ t₂) with rfl | rfl | a2
        · rfl
        · rw [f0, f1] at e; exact absurd e hne
        · rw [f0, f2 _ a2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f1] at e; exact absurd e.symm hne
        · rfl
        · rw [f1, f2 _ a2] at e; exact absurd e.symm (hv.ne hk _)
        · rw [f0, f2 _ a1] at e; exact absurd e (hu.ne hk _)
        · rw [f1, f2 _ a1] at e; exact absurd e (hv.ne hk _)
        · rw [f2 _ a1, f2 _ a2] at e
          have := cyc_inj hk hc (lo := j) (by omega) (by omega) (by omega) (by omega) e
          omega }
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩

theorem stable_off_adj_cyc {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected) {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c S) {u : V} (hu : Off c u) :
    ∃ j : ℤ, S.Adj u (cyc hk c j) := by
  let P : V → Prop := fun v => ∃ j : ℤ, v = cyc hk c j ∨ S.Adj v (cyc hk c j)
  have prop : ∀ {a b : V}, S.Adj a b → P a → P b := by
    intro a b hab ⟨j, hj⟩
    by_cases hb : Off c b
    · rcases hj with rfl | hj
      · exact ⟨j, Or.inr hab.symm⟩
      · by_cases ha : Off c a
        · have := nbr_push hk hk4 hc hcyc hb ha hab.symm hj
          rw [hst] at this
          exact ⟨_, Or.inr this⟩
        · simp only [Off, not_forall, not_not] at ha
          obtain ⟨i, hi⟩ := ha
          refine ⟨(i.val : ℤ), Or.inr ?_⟩
          have e : cyc hk c (i.val : ℤ) = a := by unfold cyc; rw [cv_self]; exact hi
          rw [e]; exact hab.symm
    · simp only [Off, not_forall, not_not] at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨(i.val : ℤ), Or.inl ?_⟩
      unfold cyc; rw [cv_self]; exact hi.symm
  have walkP : ∀ {a b : V} (w : S.Walk a b), P a → P b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (prop h ha)
  obtain ⟨w⟩ := hconn.preconnected (cyc hk c 0) u
  obtain ⟨j, hj⟩ := walkP w ⟨0, Or.inl rfl⟩
  rcases hj with hj | hj
  · exact absurd hj.symm (hu.ne hk _)
  · exact ⟨j, hj⟩

end Cycbp
