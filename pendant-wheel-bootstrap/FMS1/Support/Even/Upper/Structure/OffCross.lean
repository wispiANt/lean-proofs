module

public import FMS1.Support.Even.Upper.Structure.Two
import all FMS1.Support.Even.Upper.Structure.Two

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/OffCross.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.off_cross`: off-cycle vertices seeing opposite parity classes are adjacent

`S` stable, even `k ≥ 4`, `c` an injective `k`-cycle of `S`, `x ≠ y` off the cycle, `y ~ c_a`, `x ~ c_b`
with `b - a` odd. By `evs.two`, `x ~ c_{a+k-3}`; then `y, c_a, c_{a+1}, …, c_{a+k-3}, x` is a path on `k`
vertices, so `x ~ y`.
-/

namespace Cycbp

universe u

/-- The bridge `u, c_a, c_{a+1}, …, c_{a+k-3}, v`, for `k ≥ 4`. -/
theorem bridge_up4 {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {G : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c G) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + k - 3))) : (step k G).Adj u v := by
  let f : ℕ → V := fun t => if t = 0 then u else if t < k - 1 then cyc hk c (a - 1 + t) else v
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → t < k - 1 → f t = cyc hk c (a - 1 + t) := fun t ht ht' => by
    simp only [f, show t ≠ 0 by omega, ite_false, ht', ite_true]
  have f2 : f (k - 1) = v := by simp only [f, show k - 1 ≠ 0 by omega, ite_false, lt_irrefl, ite_false]
  have hp : IsPathFn G k f u v :=
    { pos := by omega
      start := f0
      stop := f2
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t + 2 < k) ∨ t + 2 = k) with rfl | h1 | h1
        · rw [f0, f1 1 le_rfl (by omega)]; simpa using ha
        · rw [f1 t h1.1 (by omega), f1 (t + 1) (by omega) (by omega)]
          have := hcyc (a - 1 + (t : ℤ))
          rwa [show a - 1 + (t : ℤ) + 1 = a - 1 + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
        · rw [f1 t (by omega) (by omega), show t + 1 = k - 1 by omega, f2]
          rw [show a - 1 + (t : ℤ) = a + k - 3 by omega]
          exact hb.symm
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ (1 ≤ t₁ ∧ t₁ < k - 1) ∨ t₁ = k - 1) with rfl | a1 | rfl <;>
          rcases (by omega : t₂ = 0 ∨ (1 ≤ t₂ ∧ t₂ < k - 1) ∨ t₂ = k - 1) with rfl | a2 | rfl
        · rfl
        · rw [f0, f1 _ a2.1 a2.2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f2] at e; exact absurd e huv
        · rw [f0, f1 _ a1.1 a1.2] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1.1 a1.2, f1 _ a2.1 a2.2] at e
          have := cyc_inj hk hc (lo := a) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1.1 a1.2, f2] at e; exact absurd e (hv.ne hk _)
        · rw [f0, f2] at e; exact absurd e.symm huv
        · rw [f1 _ a2.1 a2.2, f2] at e; exact absurd e.symm (hv.ne hk _)
        · rfl }
  exact Or.inr ⟨huv, hp.hasKPath⟩

theorem stable_off_cross {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {a b : ℤ}
    (hya : S.Adj y (cyc hk c a)) (hxb : S.Adj x (cyc hk c b)) (hab : Odd (b - a)) :
    S.Adj x y := by
  have hx' : S.Adj x (cyc hk c (a + k - 3)) := by
    refine stable_two hk hk4 heven hst hc hcyc hx hxb ?_
    obtain ⟨m, hm⟩ := hab
    obtain ⟨n, hn⟩ := heven
    exact ⟨n - m - 2, by push_cast [hn]; omega⟩
  have := bridge_up4 hk hk4 hc hcyc hy hx hxy.symm hya hx'
  rw [hst] at this
  exact this.symm

end Cycbp
