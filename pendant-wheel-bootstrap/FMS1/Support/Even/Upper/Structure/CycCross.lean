module

public import FMS1.Support.Even.Upper.Structure.Two
import all FMS1.Support.Even.Upper.Structure.Two
public import Mathlib.Tactic.LinearCombination

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/CycCross.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.cyc_cross`: the two parity classes of the cycle are completely joined

`S` stable, even `k ≥ 4`, `c` an injective `k`-cycle of `S`, and some vertex `x` off the cycle with a
neighbour on it. Then `c_i ~ c_j` whenever `i - j` is odd. (Paper l.365–369: `x` sees a whole parity
class (`evs.two`); for `d := (j - j') mod k ∉ {1, k-1}` odd, with `c_{j-1}` in the class of `x`, the path
`c_{j'}, c_{j'+1}, …, c_{j-1}, x, c_{j'-2}, c_{j'-3}, …, c_{j+1}, c_j` has `k` vertices.)
-/

namespace Cycbp

universe u

/-- The two-segment path `c_p, c_{p-1}, …, c_{p-g+1}, x, c_{p+1}, c_{p+2}, …, c_{p+k-1-g}`
(`c_{p-g}` skipped), so `c_p c_{p-g-1}` is an edge one round later. -/
theorem cross_path {V : Type u} {k : ℕ} (hk : 0 < k) {G : SimpleGraph V} {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c G) {x : V} (hx : Off c x) {p : ℤ} {g : ℕ}
    (hg1 : 1 ≤ g) (hg : g + 2 ≤ k) (h1 : G.Adj x (cyc hk c (p - g + 1)))
    (h2 : G.Adj x (cyc hk c (p + 1))) : (step k G).Adj (cyc hk c p) (cyc hk c (p - g - 1)) := by
  let f : ℕ → V := fun t => if t < g then cyc hk c (p - t) else if t = g then x
    else cyc hk c (p + t - g)
  have f0 : ∀ t, t < g → f t = cyc hk c (p - t) := fun t ht => by simp only [f, ht, ite_true]
  have fg : f g = x := by simp only [f, lt_irrefl, ite_false, ite_true]
  have f1 : ∀ t, g < t → f t = cyc hk c (p + t - g) := fun t ht => by
    simp only [f, show ¬ t < g by omega, show t ≠ g by omega, ite_false]
  have hp : IsPathFn G k f (cyc hk c p) (cyc hk c (p - g - 1)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; simp
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by right; left; push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < g ∨ t + 1 = g ∨ t = g ∨ g < t) with a1 | a1 | a1 | a1
        · rw [f0 t (by omega), f0 (t + 1) a1]
          have := (hcyc (p - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show p - ((t + 1 : ℕ) : ℤ) + 1 = p - (t : ℤ) by push_cast; ring] at this
        · rw [f0 t (by omega), a1, fg]
          rw [show p - (t : ℤ) = p - g + 1 by omega]
          exact h1.symm
        · rw [a1, fg, f1 (g + 1) (by omega)]
          rw [show p + ((g + 1 : ℕ) : ℤ) - g = p + 1 by push_cast; ring]
          exact h2
        · rw [f1 t a1, f1 (t + 1) (by omega)]
          have := hcyc (p + (t : ℤ) - g)
          rwa [show p + (t : ℤ) - g + 1 = p + ((t + 1 : ℕ) : ℤ) - g by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < g ∨ t₁ = g ∨ g < t₁) with a1 | a1 | a1 <;>
          rcases (by omega : t₂ < g ∨ t₂ = g ∨ g < t₂) with a2 | a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p - g + 1) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f0 _ a1, a2, fg] at e; exact absurd e (hx.ne hk _)
        · rw [f0 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p - g + 1) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [a1, fg, f0 _ a2] at e; exact absurd e.symm (hx.ne hk _)
        · omega
        · rw [a1, fg, f1 _ a2] at e; exact absurd e.symm (hx.ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p - g + 1) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1, a2, fg] at e; exact absurd e (hx.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p - g + 1) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hne : cyc hk c p ≠ cyc hk c (p - g - 1) := fun e => by
    have := cyc_inj hk hc (lo := p - g - 1) (by omega) (by omega) (by omega) (by omega) e
    omega
  exact Or.inr ⟨hne, hp.hasKPath⟩

theorem stable_cyc_cross {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {a : ℤ} (hxa : S.Adj x (cyc hk c a))
    {i j : ℤ} (hij : Odd (i - j)) : S.Adj (cyc hk c i) (cyc hk c j) := by
  obtain ⟨n, hn⟩ := heven
  have hnZ : (k : ℤ) = n + n := by exact_mod_cast hn
  set d := (i - j) % k with hd
  set q := (i - j) / k with hq
  have hdq : d + k * q = i - j := Int.emod_add_mul_ediv (i - j) k
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hd1 : d < k := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨mo, hmo⟩ := hij
  have hdodd : ∃ e : ℤ, d = 2 * e + 1 :=
    ⟨mo - n * q, by linear_combination hmo + hdq - q * hnZ⟩
  obtain ⟨e, he⟩ := hdodd
  have hzi : cyc hk c i = cyc hk c (j + d) := by
    unfold cyc; congr 1; apply cv_eq_of_dvd hk
    exact ⟨q, by linear_combination -hdq⟩
  rw [hzi]
  have two : ∀ t : ℤ, Even (t - a) → S.Adj x (cyc hk c t) := fun t ht =>
    stable_two hk hk4 ⟨n, hn⟩ hst hc hcyc hx hxa ht
  -- cycle edges
  by_cases h1 : d = 1
  · rw [h1]; exact (hcyc j).symm
  by_cases h2 : d = k - 1
  · rw [cyc_shift hk (x := j + d) (y := j - 1) (by omega)]
    have := hcyc (j - 1)
    rwa [show j - 1 + 1 = j by ring] at this
  rcases Int.even_or_odd (a - (j + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- `x` is in the class of `c_{j+1}`: path from `c_j`
    have := cross_path hk hc hcyc hx (p := j) (g := (k - 1 - d).toNat) (by omega) (by omega)
      (two _ ⟨-r - n + e + 1, by omega⟩) (two _ ⟨-r, by omega⟩)
    rw [hst, cyc_shift hk (x := j - ((k - 1 - d).toNat : ℤ) - 1) (y := j + d) (by omega)] at this
    exact this.symm
  · -- `x` is in the class of `c_j`: path from `c_{j+d}`
    have := cross_path hk hc hcyc hx (p := j + d) (g := (d - 1).toNat) (by omega) (by omega)
      (two _ ⟨-r, by omega⟩) (two _ ⟨e - r, by omega⟩)
    rwa [hst, show j + d - ((d - 1).toNat : ℤ) - 1 = j by omega] at this

end Cycbp
