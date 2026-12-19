module

public import FMS1.Cycbp.OrderK
import all FMS1.Cycbp.OrderK

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/CyclePend.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2.
   Two landing-path docstrings also correct the indexing to a₀ through a_{ℓ−1}. -/

@[expose] public section

/-
# A cycle with a vertex attached (stage 5, part 1): the four moves, the two-step walk

Paper: `sec_close.tex`, Lemma "four moves", Lemma "two-step walk", Theorem "a cycle with a vertex
attached". `H` is any graph, `c : Fin k → V` an injective labelling of a `k`-cycle of `H`
(`CycOf`: `c_x c_{x+1}` is an edge for every integer `x`, indices mod `k`), and `cyc x = c_x`.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- The cycle vertex `c_x`. -/
def cyc (hk : 0 < k) (c : Fin k → V) (x : ℤ) : V := c (cv hk x)

/-- `G` contains the `k`-cycle `c_0 c_1 ⋯ c_{k-1} c_0`. -/
def CycOf (hk : 0 < k) (c : Fin k → V) (G : SimpleGraph V) : Prop :=
  ∀ x : ℤ, G.Adj (cyc hk c x) (cyc hk c (x + 1))

/-- `u` is off the cycle. -/
def Off (c : Fin k → V) (u : V) : Prop := ∀ i, c i ≠ u

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

include hc in
theorem cyc_inj {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y) (hy1 : y < lo + k)
    (h : cyc hk c x = cyc hk c y) : x = y :=
  cv_inj hk hx0 hx1 hy0 hy1 (hc h)

/-- Representatives that differ by a small multiple of `k` name the same cycle vertex. -/
theorem cyc_shift {x y : ℤ} (h : x = y ∨ x = y + k ∨ x = y - k ∨ x = y + 2 * k ∨ x = y - 2 * k) :
    cyc hk c x = cyc hk c y := by
  unfold cyc
  congr 1
  apply cv_eq_of_dvd hk
  rcases h with h | h | h | h | h
  · exact ⟨0, by rw [h]; ring⟩
  · exact ⟨1, by rw [h]; ring⟩
  · exact ⟨-1, by rw [h]; ring⟩
  · exact ⟨2, by rw [h]; ring⟩
  · exact ⟨-2, by rw [h]; ring⟩

theorem CycOf.mono {G G' : SimpleGraph V} (h : CycOf hk c G) (hle : G ≤ G') : CycOf hk c G' :=
  fun x => hle (h x)

theorem CycOf.proc {G : SimpleGraph V} (h : CycOf hk c G) (i : ℕ) : CycOf hk c (proc k G i) :=
  h.mono hk (le_proc k G i)

theorem Off.ne {u : V} (h : Off c u) (x : ℤ) : cyc hk c x ≠ u := h _

/-! ## The four moves -/

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

/-- **Move (ii), two-step**, `+2`: `u, c_j, c_{j-1}, …, c_{j-k+2}`. -/
theorem mv_two_up (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {j : ℤ} (h : G.Adj u (cyc hk c j)) :
    (step k G).Adj u (cyc hk c (j + 2)) := by
  let f : ℕ → V := fun t => if t = 0 then u else cyc hk c (j + 1 - t)
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → f t = cyc hk c (j + 1 - t) := fun t ht => by
    simp only [f, show t ≠ 0 by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (j + 2)) :=
    { pos := by omega
      start := f0
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ 1 ≤ t) with rfl | h1
        · rw [f0, f1 1 le_rfl]; simpa using h
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := (hcyc (j + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show j + 1 - ((t + 1 : ℕ) : ℤ) + 1 = j + 1 - (t : ℤ) by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ 1 ≤ t₁) with rfl | a1 <;>
          rcases (by omega : t₂ = 0 ∨ 1 ≤ t₂) with rfl | a2
        · rfl
        · rw [f0, f1 _ a2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f1 _ a1] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := j + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega }
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩

/-- **Move (ii), two-step**, `-2`: `u, c_j, c_{j+1}, …, c_{j+k-2}`. -/
theorem mv_two_down (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {j : ℤ} (h : G.Adj u (cyc hk c j)) :
    (step k G).Adj u (cyc hk c (j - 2)) := by
  let f : ℕ → V := fun t => if t = 0 then u else cyc hk c (j - 1 + t)
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → f t = cyc hk c (j - 1 + t) := fun t ht => by
    simp only [f, show t ≠ 0 by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (j - 2)) :=
    { pos := by omega
      start := f0
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ 1 ≤ t) with rfl | h1
        · rw [f0, f1 1 le_rfl]; simpa using h
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := hcyc (j - 1 + (t : ℤ))
          rwa [show j - 1 + (t : ℤ) + 1 = j - 1 + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ 1 ≤ t₁) with rfl | a1 <;>
          rcases (by omega : t₂ = 0 ∨ 1 ≤ t₂) with rfl | a2
        · rfl
        · rw [f0, f1 _ a2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f1 _ a1] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := j) (by omega) (by omega) (by omega) (by omega) e
          omega }
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩

/-- **Move (iii), bridge**, `a' = a - 3`: `u, c_a, c_{a+1}, …, c_{a+k-3}, v`. -/
theorem mv_bridge_up (hk5 : 5 ≤ k) {u v : V} (hu : Off c u) (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a - 3))) : (step k G).Adj u v := by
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
          rw [cyc_shift hk (x := a - 1 + (t : ℤ)) (y := a - 3)
            (by right; left; push_cast [show 2 ≤ k by omega]; omega)]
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

/-- **Move (iii), bridge**, `a' = a + 3`: `u, c_a, c_{a-1}, …, c_{a-k+3}, v`. -/
theorem mv_bridge_down (hk5 : 5 ≤ k) {u v : V} (hu : Off c u) (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + 3))) : (step k G).Adj u v := by
  let f : ℕ → V := fun t => if t = 0 then u else if t < k - 1 then cyc hk c (a + 1 - t) else v
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → t < k - 1 → f t = cyc hk c (a + 1 - t) := fun t ht ht' => by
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
          have := (hcyc (a + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show a + 1 - ((t + 1 : ℕ) : ℤ) + 1 = a + 1 - (t : ℤ) by push_cast; ring] at this
        · rw [f1 t (by omega) (by omega), show t + 1 = k - 1 by omega, f2]
          rw [cyc_shift hk (x := a + 1 - (t : ℤ)) (y := a + 3)
            (by right; right; left; push_cast [show 2 ≤ k by omega]; omega)]
          exact hb.symm
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ (1 ≤ t₁ ∧ t₁ < k - 1) ∨ t₁ = k - 1) with rfl | a1 | rfl <;>
          rcases (by omega : t₂ = 0 ∨ (1 ≤ t₂ ∧ t₂ < k - 1) ∨ t₂ = k - 1) with rfl | a2 | rfl
        · rfl
        · rw [f0, f1 _ a2.1 a2.2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f2] at e; exact absurd e huv
        · rw [f0, f1 _ a1.1 a1.2] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1.1 a1.2, f1 _ a2.1 a2.2] at e
          have := cyc_inj hk hc (lo := a + 3 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1.1 a1.2, f2] at e; exact absurd e (hv.ne hk _)
        · rw [f0, f2] at e; exact absurd e.symm huv
        · rw [f1 _ a2.1 a2.2, f2] at e; exact absurd e.symm (hv.ne hk _)
        · rfl }
  exact Or.inr ⟨huv, hp.hasKPath⟩

/-- **Move (i), landing**, `-`: `a_0, …, a_{ℓ-1}, c_s, c_{s+1}, …, c_{s+k-ℓ-1}`; the path `a` goes from `u`
(`t = 0`) to `c_s` (`t = ℓ`) with `a_0, …, a_{ℓ-1}` off the cycle. -/
theorem mv_land_minus {u : V} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ + 2 ≤ k) {s : ℤ} {a : ℕ → V}
    (ha : IsPathFn G (ℓ + 1) a u (cyc hk c s)) (hoff : ∀ t, t < ℓ → Off c (a t)) :
    (step k G).Adj u (cyc hk c (s - ℓ - 1)) := by
  let f : ℕ → V := fun t => if t < ℓ then a t else cyc hk c (s + t - ℓ)
  have f0 : ∀ t, t < ℓ → f t = a t := fun t ht => by simp only [f, ht, ite_true]
  have f1 : ∀ t, ℓ ≤ t → f t = cyc hk c (s + t - ℓ) := fun t ht => by
    simp only [f, show ¬ t < ℓ by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (s - ℓ - 1)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; exact ha.start
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < ℓ ∨ t + 1 = ℓ ∨ ℓ ≤ t) with h1 | h1 | h1
        · rw [f0 t (by omega), f0 (t + 1) h1]; exact ha.adj t (by omega)
        · rw [f0 t (by omega), f1 (t + 1) (by omega)]
          have := ha.adj t (by omega)
          have hs : a ℓ = cyc hk c s := by have := ha.stop; rwa [show ℓ + 1 - 1 = ℓ by omega] at this
          rw [h1, hs] at this
          rwa [show s + ((t + 1 : ℕ) : ℤ) - ℓ = s by push_cast; omega]
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := hcyc (s + (t : ℤ) - ℓ)
          rwa [show s + (t : ℤ) - ℓ + 1 = s + ((t + 1 : ℕ) : ℤ) - ℓ by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < ℓ ∨ ℓ ≤ t₁) with a1 | a1 <;>
          rcases (by omega : t₂ < ℓ ∨ ℓ ≤ t₂) with a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e; exact ha.inj _ _ (by omega) (by omega) e
        · rw [f0 _ a1, f1 _ a2] at e; exact absurd e.symm ((hoff _ a1).ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e; exact absurd e ((hoff _ a2).ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := s) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hu : Off c u := by rw [← ha.start]; exact hoff 0 (by omega)
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩

/-- **Move (i), landing**, `+`: `a_0, …, a_{ℓ-1}, c_s, c_{s-1}, …, c_{s-k+ℓ+1}`. -/
theorem mv_land_plus {u : V} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ + 2 ≤ k) {s : ℤ} {a : ℕ → V}
    (ha : IsPathFn G (ℓ + 1) a u (cyc hk c s)) (hoff : ∀ t, t < ℓ → Off c (a t)) :
    (step k G).Adj u (cyc hk c (s + ℓ + 1)) := by
  let f : ℕ → V := fun t => if t < ℓ then a t else cyc hk c (s - t + ℓ)
  have f0 : ∀ t, t < ℓ → f t = a t := fun t ht => by simp only [f, ht, ite_true]
  have f1 : ∀ t, ℓ ≤ t → f t = cyc hk c (s - t + ℓ) := fun t ht => by
    simp only [f, show ¬ t < ℓ by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (s + ℓ + 1)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; exact ha.start
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < ℓ ∨ t + 1 = ℓ ∨ ℓ ≤ t) with h1 | h1 | h1
        · rw [f0 t (by omega), f0 (t + 1) h1]; exact ha.adj t (by omega)
        · rw [f0 t (by omega), f1 (t + 1) (by omega)]
          have := ha.adj t (by omega)
          have hs : a ℓ = cyc hk c s := by have := ha.stop; rwa [show ℓ + 1 - 1 = ℓ by omega] at this
          rw [h1, hs] at this
          rwa [show s - ((t + 1 : ℕ) : ℤ) + ℓ = s by push_cast; omega]
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := (hcyc (s - ((t + 1 : ℕ) : ℤ) + ℓ)).symm
          rwa [show s - ((t + 1 : ℕ) : ℤ) + ℓ + 1 = s - (t : ℤ) + ℓ by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < ℓ ∨ ℓ ≤ t₁) with a1 | a1 <;>
          rcases (by omega : t₂ < ℓ ∨ ℓ ≤ t₂) with a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e; exact ha.inj _ _ (by omega) (by omega) e
        · rw [f0 _ a1, f1 _ a2] at e; exact absurd e.symm ((hoff _ a1).ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e; exact absurd e ((hoff _ a2).ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := s + ℓ + 1 - k) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hu : Off c u := by rw [← ha.start]; exact hoff 0 (by omega)
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩

/-- **Move (iv), chord**, first form, with `v = u + g`, `1 ≤ g ≤ k-2`:
`c_{u+1}, …, c_{u+g}, w, c_u, c_{u-1}, …, c_{u-(k-g-2)}`. -/
theorem mv_chord_up' (hk3 : 3 ≤ k) {w : V} (hw : Off c w) {p : ℤ} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g + 2 ≤ k) (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c (p + g))) :
    (step k G).Adj (cyc hk c (p + 1)) (cyc hk c (p + g + 2)) := by
  let f : ℕ → V := fun t => if t < g then cyc hk c (p + 1 + t) else if t = g then w
    else cyc hk c (p + g + 1 - t)
  have f0 : ∀ t, t < g → f t = cyc hk c (p + 1 + t) := fun t ht => by simp only [f, ht, ite_true]
  have fg : f g = w := by simp only [f, lt_irrefl, ite_false, ite_true]
  have f1 : ∀ t, g < t → f t = cyc hk c (p + g + 1 - t) := fun t ht => by
    simp only [f, show ¬ t < g by omega, show t ≠ g by omega, ite_false]
  have hp : IsPathFn G k f (cyc hk c (p + 1)) (cyc hk c (p + g + 2)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; simp
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < g ∨ t + 1 = g ∨ t = g ∨ g < t) with a1 | a1 | a1 | a1
        · rw [f0 t (by omega), f0 (t + 1) a1]
          have := hcyc (p + 1 + (t : ℤ))
          rwa [show p + 1 + (t : ℤ) + 1 = p + 1 + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
        · rw [f0 t (by omega), a1, fg]
          rw [show p + 1 + (t : ℤ) = p + g by omega]
          exact h2.symm
        · rw [a1, fg, f1 (g + 1) (by omega)]
          rw [show p + g + 1 - ((g + 1 : ℕ) : ℤ) = p by push_cast; ring]
          exact h1
        · rw [f1 t a1, f1 (t + 1) (by omega)]
          have := (hcyc (p + g + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show p + g + 1 - ((t + 1 : ℕ) : ℤ) + 1 = p + g + 1 - (t : ℤ) by push_cast; ring]
            at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < g ∨ t₁ = g ∨ g < t₁) with a1 | a1 | a1 <;>
          rcases (by omega : t₂ < g ∨ t₂ = g ∨ g < t₂) with a2 | a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f0 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f0 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [a1, fg, f0 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · omega
        · rw [a1, fg, f1 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hne : cyc hk c (p + 1) ≠ cyc hk c (p + g + 2) := fun e => by
    have := cyc_inj hk hc (lo := p + 1) (by omega) (by omega) (by omega) (by omega) e
    omega
  exact Or.inr ⟨hne, hp.hasKPath⟩

/-- **Move (iv), chord**, second form, with `v = u - g`: `c_{u-1}, …, c_{u-g}, w, c_u, …`. -/
theorem mv_chord_down' (hk3 : 3 ≤ k) {w : V} (hw : Off c w) {p : ℤ} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g + 2 ≤ k) (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c (p - g))) :
    (step k G).Adj (cyc hk c (p - 1)) (cyc hk c (p - g - 2)) := by
  let f : ℕ → V := fun t => if t < g then cyc hk c (p - 1 - t) else if t = g then w
    else cyc hk c (p - g - 1 + t)
  have f0 : ∀ t, t < g → f t = cyc hk c (p - 1 - t) := fun t ht => by simp only [f, ht, ite_true]
  have fg : f g = w := by simp only [f, lt_irrefl, ite_false, ite_true]
  have f1 : ∀ t, g < t → f t = cyc hk c (p - g - 1 + t) := fun t ht => by
    simp only [f, show ¬ t < g by omega, show t ≠ g by omega, ite_false]
  have hp : IsPathFn G k f (cyc hk c (p - 1)) (cyc hk c (p - g - 2)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; simp
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < g ∨ t + 1 = g ∨ t = g ∨ g < t) with a1 | a1 | a1 | a1
        · rw [f0 t (by omega), f0 (t + 1) a1]
          have := (hcyc (p - 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show p - 1 - ((t + 1 : ℕ) : ℤ) + 1 = p - 1 - (t : ℤ) by push_cast; ring] at this
        · rw [f0 t (by omega), a1, fg]
          rw [show p - 1 - (t : ℤ) = p - g by omega]
          exact h2.symm
        · rw [a1, fg, f1 (g + 1) (by omega)]
          rw [show p - g - 1 + ((g + 1 : ℕ) : ℤ) = p by push_cast; ring]
          exact h1
        · rw [f1 t a1, f1 (t + 1) (by omega)]
          have := hcyc (p - g - 1 + (t : ℤ))
          rwa [show p - g - 1 + (t : ℤ) + 1 = p - g - 1 + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
            at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < g ∨ t₁ = g ∨ g < t₁) with a1 | a1 | a1 <;>
          rcases (by omega : t₂ < g ∨ t₂ = g ∨ g < t₂) with a2 | a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p - g) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f0 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f0 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p - g) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [a1, fg, f0 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · omega
        · rw [a1, fg, f1 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p - g) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p - g) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hne : cyc hk c (p - 1) ≠ cyc hk c (p - g - 2) := fun e => by
    have := cyc_inj hk hc (lo := p - g - 2) (by omega) (by omega) (by omega) (by omega) e
    omega
  exact Or.inr ⟨hne, hp.hasKPath⟩

end Cyc


/-! ## The two-step walk -/

/-- `β ≢ ±1 (mod k)`, for `-2k ≤ β < 2k`. -/
def NotPM1 (k : ℕ) (β : ℤ) : Prop :=
  β ≠ 1 - 2 * k ∧ β ≠ 1 - k ∧ β ≠ 1 ∧ β ≠ 1 + k ∧ β ≠ -1 - k ∧ β ≠ -1 ∧ β ≠ k - 1 ∧ β ≠ 2 * k - 1

/-- Every residue `β ≢ ±1` is `2m` with `|m| ≤ h - 1` (`k` odd). -/
theorem half (hk5 : 5 ≤ k) (hko : k % 2 = 1) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : ∃ m : ℤ, 3 - (k : ℤ) ≤ 2 * m ∧ 2 * m ≤ k - 3 ∧
      (β = 2 * m ∨ β = 2 * m + k ∨ β = 2 * m - k ∨ β = 2 * m + 2 * k ∨ β = 2 * m - 2 * k) := by
  unfold NotPM1 at hn
  rcases (by omega : β < -k ∨ (-k ≤ β ∧ β < 0) ∨ (0 ≤ β ∧ β < k) ∨ k ≤ β) with h | h | h | h
  · rcases Int.emod_two_eq_zero_or_one (β + 2 * k) with e | e
    · exact ⟨(β + 2 * k) / 2, by omega, by omega, by omega⟩
    · exact ⟨(β + k) / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one (β + k) with e | e
    · exact ⟨(β + k) / 2, by omega, by omega, by omega⟩
    · exact ⟨β / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one β with e | e
    · exact ⟨β / 2, by omega, by omega, by omega⟩
    · exact ⟨(β - k) / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one (β - k) with e | e
    · exact ⟨(β - k) / 2, by omega, by omega, by omega⟩
    · exact ⟨(β - 2 * k) / 2, by omega, by omega, by omega⟩

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- Move (ii) iterated: from `u c_j ∈ H_r`, `u c_{j+2t} ∈ H_{r+n}` for `|t| ≤ n`. -/
theorem walk (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) :
    ∀ n : ℕ, ∀ t : ℤ, -(n : ℤ) ≤ t → t ≤ n → (proc k H (r + n)).Adj u (cyc hk c (j + 2 * t)) := by
  intro n
  induction n with
  | zero =>
    intro t h0 h1
    have : t = 0 := by omega
    subst this
    simpa using h
  | succ n ih =>
    intro t h0 h1
    rcases (by omega : (-(n : ℤ) ≤ t ∧ t ≤ n) ∨ t = n + 1 ∨ t = -(n : ℤ) - 1) with ht | ht | ht
    · exact proc_mono k H (by omega) (ih t ht.1 ht.2)
    · have := mv_two_up hk hc (hcyc.proc hk (r + n)) hk3 hu (ih n (by omega) le_rfl)
      rw [show r + (n + 1) = r + n + 1 by omega, proc_succ, ht]
      rwa [show j + 2 * ((n : ℤ) + 1) = j + 2 * (n : ℤ) + 2 by ring]
    · have := mv_two_down hk hc (hcyc.proc hk (r + n)) hk3 hu (ih (-(n : ℤ)) le_rfl (by omega))
      rw [show r + (n + 1) = r + n + 1 by omega, proc_succ, ht]
      rwa [show j + 2 * (-(n : ℤ) - 1) = j + 2 * -(n : ℤ) - 2 by ring]

/-- **Lemma "two-step walk".** From `u c_j ∈ H_r`, `u c_{j+β} ∈ H_{r+h-1}` for every `β ≢ ±1`. -/
theorem twostep (hk5 : 5 ≤ k) (hko : k % 2 = 1) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : (proc k H (r + (k - 3) / 2)).Adj u (cyc hk c (j + β)) := by
  obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko h0 h1 hn
  have := walk hk hc hcyc (by omega) hu h ((k - 3) / 2) m (by omega) (by omega)
  rwa [cyc_shift hk (x := j + β) (y := j + 2 * m) (by omega)]

omit hc hcyc in
/-- Every cycle index has a representative in every window. -/
theorem cyc_rep (y lo : ℤ) : ∃ z, lo ≤ z ∧ z < lo + k ∧ cyc hk c y = cyc hk c z := by
  obtain ⟨z, h0, h1, hz⟩ := exists_cv hk (cv hk y) lo
  exact ⟨z, h0, h1, by unfold cyc; rw [hz]⟩

omit hcyc in
/-- Move (iv), first form, by representatives: `w c_p`, `w c_q ∈ G`, `q - p ≢ 0, -1` give
`c_{p+1} c_{q+2}` one round later. -/
theorem mv_chord_up {G : SimpleGraph V} (hG : CycOf hk c G) (hk3 : 3 ≤ k) {w : V} (hw : Off c w)
    {p q : ℤ} (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c q)) (r0 : -(k : ℤ) < q - p)
    (r1 : q - p < k) (n0 : q - p ≠ 0) (n1 : q - p ≠ -1) (n2 : q - p ≠ k - 1) :
    (step k G).Adj (cyc hk c (p + 1)) (cyc hk c (q + 2)) := by
  rcases (by omega : 1 ≤ q - p ∨ q - p ≤ -2) with h | h
  · have := mv_chord_up' hk hc hG hk3 hw (g := (q - p).toNat) (by omega) (by omega) h1
      (by rwa [show p + ((q - p).toNat : ℤ) = q by omega])
    rwa [show p + ((q - p).toNat : ℤ) + 2 = q + 2 by omega] at this
  · have := mv_chord_up' hk hc hG hk3 hw (g := (q - p + k).toNat) (by omega) (by omega) h1
      (by rwa [cyc_shift hk (x := p + ((q - p + k).toNat : ℤ)) (y := q) (by omega)])
    rwa [cyc_shift hk (x := p + ((q - p + k).toNat : ℤ) + 2) (y := q + 2) (by omega)] at this

omit hcyc in
/-- Move (iv), second form, by representatives: gives `c_{p-1} c_{q-2}`. -/
theorem mv_chord_down {G : SimpleGraph V} (hG : CycOf hk c G) (hk3 : 3 ≤ k) {w : V} (hw : Off c w)
    {p q : ℤ} (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c q)) (r0 : -(k : ℤ) < q - p)
    (r1 : q - p < k) (n0 : q - p ≠ 0) (n1 : q - p ≠ 1) (n2 : q - p ≠ 1 - k) :
    (step k G).Adj (cyc hk c (p - 1)) (cyc hk c (q - 2)) := by
  rcases (by omega : 1 ≤ p - q ∨ p - q ≤ -2) with h | h
  · have := mv_chord_down' hk hc hG hk3 hw (g := (p - q).toNat) (by omega) (by omega) h1
      (by rwa [show p - ((p - q).toNat : ℤ) = q by omega])
    rwa [show p - ((p - q).toNat : ℤ) - 2 = q - 2 by omega] at this
  · have := mv_chord_down' hk hc hG hk3 hw (g := (p - q + k).toNat) (by omega) (by omega) h1
      (by rwa [cyc_shift hk (x := p - ((p - q + k).toNat : ℤ)) (y := q) (by omega)])
    rwa [cyc_shift hk (x := p - ((p - q + k).toNat : ℤ) - 2) (y := q - 2) (by omega)] at this

/-! ## Theorem "a cycle with a vertex attached" -/

/-- **Case (A).** If some vertex `w` off `C` is adjacent to `c_{s₀}`, any two vertices of `C` are
adjacent in `H_h`. -/
theorem caseA (hk5 : 5 ≤ k) (hko : k % 2 = 1) {w : V} (hw : Off c w) {s0 : ℤ}
    (hws : H.Adj w (cyc hk c s0)) {a a' : ℤ} (hne : cyc hk c a ≠ cyc hk c a') :
    (proc k H ((k - 1) / 2)).Adj (cyc hk c a) (cyc hk c a') := by
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) a s0
  obtain ⟨z', hz0', hz1', ez'⟩ := cyc_rep hk (c := c) a' s0
  rw [ez, ez'] at hne ⊢
  have hzz : z ≠ z' := fun e => hne (by rw [e])
  have hT : (k - 1) / 2 = (k - 3) / 2 + 1 := by omega
  -- cycle edges
  by_cases hc1 : z' = z + 1 ∨ z' = z + 1 - k
  · have := (hcyc.proc hk ((k - 1) / 2)) z
    rwa [cyc_shift hk (x := z + 1) (y := z') (by omega)] at this
  by_cases hc2 : z = z' + 1 ∨ z = z' + 1 - k
  · have := (hcyc.proc hk ((k - 1) / 2)) z'
    rw [cyc_shift hk (x := z' + 1) (y := z) (by omega)] at this
    exact this.symm
  -- w is adjacent to c_{s0+β}, β ≢ ±1, in H_{h-1}
  have tw : ∀ β : ℤ, -2 * (k : ℤ) ≤ β → β < 2 * k → NotPM1 k β →
      (proc k H ((k - 3) / 2)).Adj w (cyc hk c (s0 + β)) := fun β h0 h1 hn => by
    have := twostep hk hc hcyc hk5 hko hw (r := 0) (by rw [proc_zero]; exact hws) h0 h1 hn
    rwa [Nat.zero_add] at this
  have hG := hcyc.proc hk ((k - 3) / 2)
  rw [hT, proc_succ]
  by_cases c1 : z - s0 ≠ 0 ∧ z - s0 ≠ 2 ∧ z' - s0 ≠ 1 ∧ z' - s0 ≠ 3
  · have := mv_chord_up hk hc hG (by omega) hw (p := z - 1) (q := z' - 2)
      (by have := tw (z - 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z - 1 - s0) = z - 1 by ring] at this)
      (by have := tw (z' - 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' - 2 - s0) = z' - 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show z - 1 + 1 = z by ring, show z' - 2 + 2 = z' by ring] at this
  by_cases c2 : z' - s0 ≠ 0 ∧ z' - s0 ≠ 2 ∧ z - s0 ≠ 1 ∧ z - s0 ≠ 3
  · have := mv_chord_up hk hc hG (by omega) hw (p := z' - 1) (q := z - 2)
      (by have := tw (z' - 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' - 1 - s0) = z' - 1 by ring] at this)
      (by have := tw (z - 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z - 2 - s0) = z - 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show z' - 1 + 1 = z' by ring, show z - 2 + 2 = z by ring] at this
    exact this.symm
  by_cases c3 : z - s0 ≠ 0 ∧ z - s0 ≠ k - 2 ∧ z' - s0 ≠ k - 3 ∧ z' - s0 ≠ k - 1
  · have := mv_chord_down hk hc hG (by omega) hw (p := z + 1) (q := z' + 2)
      (by have := tw (z + 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z + 1 - s0) = z + 1 by ring] at this)
      (by have := tw (z' + 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' + 2 - s0) = z' + 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show z + 1 - 1 = z by ring, show z' + 2 - 2 = z' by ring] at this
  · have c4 : z' - s0 ≠ 0 ∧ z' - s0 ≠ k - 2 ∧ z - s0 ≠ k - 3 ∧ z - s0 ≠ k - 1 := by omega
    have := mv_chord_down hk hc hG (by omega) hw (p := z' + 1) (q := z + 2)
      (by have := tw (z' + 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' + 1 - s0) = z' + 1 by ring] at this)
      (by have := tw (z + 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z + 2 - s0) = z + 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show z' + 1 - 1 = z' by ring, show z + 2 - 2 = z by ring] at this
    exact this.symm

omit hc hcyc in
/-- Landing data: a path `x = a_0, …, a_ℓ = c_s` with `a_0, …, a_{ℓ-1}` off `C`, `1 ≤ ℓ ≤ k-3`. -/
def Land (x : V) (ℓ : ℕ) (s : ℤ) : Prop :=
  1 ≤ ℓ ∧ ℓ + 3 ≤ k ∧ ∃ a : ℕ → V, IsPathFn H (ℓ + 1) a x (cyc hk c s) ∧ ∀ t, t < ℓ → Off c (a t)

omit hc hcyc in
theorem Land.rep {x : V} {ℓ : ℕ} {s s' : ℤ} (hl : Land hk (c := c) (H := H) x ℓ s)
    (e : cyc hk c s = cyc hk c s') : Land hk (c := c) (H := H) x ℓ s' := by
  obtain ⟨h1, h2, a, ha, hoff⟩ := hl
  exact ⟨h1, h2, a, by rw [← e]; exact ha, hoff⟩

/-- Move (i) from landing data, both directions, in `H_1`. -/
theorem land_both (_hk5 : 5 ≤ k) {x : V} {ℓ : ℕ} {s : ℤ} (hl : Land hk (c := c) (H := H) x ℓ s) :
    (proc k H 1).Adj x (cyc hk c (s + ℓ + 1)) ∧ (proc k H 1).Adj x (cyc hk c (s - ℓ - 1)) := by
  obtain ⟨h1, h2, a, ha, hoff⟩ := hl
  rw [proc_succ, proc_zero]
  exact ⟨mv_land_plus hk hc hcyc h1 (by omega) ha hoff, mv_land_minus hk hc hcyc h1 (by omega) ha hoff⟩

/-- **Case (B).** `x` off `C` with landing data, `y` on `C`. -/
theorem caseB (hk5 : 5 ≤ k) (hko : k % 2 = 1) {x : V} (hx : Off c x) {ℓ : ℕ} {s : ℤ}
    (hl : Land hk (c := c) (H := H) x ℓ s) (a' : ℤ) :
    (proc k H ((k - 1) / 2)).Adj x (cyc hk c a') := by
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) a' s
  rw [ez]
  have hℓ := hl.1
  have hℓ' := hl.2.1
  obtain ⟨L1, L2⟩ := land_both hk hc hcyc hk5 hl
  have hT : (k - 1) / 2 = 1 + (k - 3) / 2 := by omega
  rcases (by unfold NotPM1; omega : NotPM1 k (z - (s + ℓ + 1)) ∨ NotPM1 k (z - (s - ℓ - 1))) with
    hn | hn
  · have := twostep hk hc hcyc hk5 hko hx L1 (by omega) (by omega) hn
    rwa [← hT, show s + ℓ + 1 + (z - (s + ℓ + 1)) = z by ring] at this
  · have := twostep hk hc hcyc hk5 hko hx L2 (by omega) (by omega) hn
    rwa [← hT, show s - ℓ - 1 + (z - (s - ℓ - 1)) = z by ring] at this

/-- **Case (C)**, `k ≥ 7`: `x`, `y` both off `C` with landing data. -/
theorem caseC (hk7 : 7 ≤ k) (hko : k % 2 = 1) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y)
    {ℓ ℓ' : ℕ} {s s' : ℤ} (hlx : Land hk (c := c) (H := H) x ℓ s)
    (hly : Land hk (c := c) (H := H) y ℓ' s') : (proc k H ((k - 1) / 2)).Adj x y := by
  have hk5 : 5 ≤ k := by omega
  obtain ⟨A, hA0, hA1, eA⟩ := cyc_rep hk (c := c) (s + (ℓ : ℤ) + 1) 0
  obtain ⟨B, hB0, hB1, eB⟩ := cyc_rep hk (c := c) (s' + (ℓ' : ℤ) + 1) 0
  have LA := (land_both hk hc hcyc hk5 hlx).1
  have LB := (land_both hk hc hcyc hk5 hly).1
  rw [eA] at LA
  rw [eB] at LB
  have hq : 2 + (k - 1) / 4 ≤ (k - 1) / 2 := by omega
  rcases (by unfold NotPM1; omega : NotPM1 k (A - B - 3) ∨ NotPM1 k (A - B + 3)) with hn | hn
  · obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko (β := A - B - 3) (by omega) (by omega) hn
    have Wx := walk hk hc hcyc (by omega) hx LA ((k - 1) / 4) (-(m / 2)) (by omega) (by omega)
    have Wy := walk hk hc hcyc (by omega) hy LB ((k - 1) / 4) (m - m / 2) (by omega) (by omega)
    rw [cyc_shift hk (x := B + 2 * (m - m / 2)) (y := A + 2 * -(m / 2) - 3) (by omega)] at Wy
    have := mv_bridge_up hk hc (hcyc.proc hk _) hk5 hx hy hxy Wx Wy
    rw [← proc_succ] at this
    exact proc_mono k H (by omega) this
  · obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko (β := A - B + 3) (by omega) (by omega) hn
    have Wx := walk hk hc hcyc (by omega) hx LA ((k - 1) / 4) (-(m / 2)) (by omega) (by omega)
    have Wy := walk hk hc hcyc (by omega) hy LB ((k - 1) / 4) (m - m / 2) (by omega) (by omega)
    rw [cyc_shift hk (x := B + 2 * (m - m / 2)) (y := A + 2 * -(m / 2) + 3) (by omega)] at Wy
    have := mv_bridge_down hk hc (hcyc.proc hk _) hk5 hx hy hxy Wx Wy
    rw [← proc_succ] at this
    exact proc_mono k H (by omega) this

omit hc hcyc in
/-- **Case (C5)**, `k = 5`: `x`, `y` both off `C`, each adjacent to a vertex of `C`. -/
theorem caseC5 (hk : 0 < 5) {c : Fin 5 → V} (hc : Function.Injective c) {H : SimpleGraph V}
    (hcyc : CycOf hk c H) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {s s' : ℤ}
    (hxs : H.Adj x (cyc hk c s)) (hys : H.Adj y (cyc hk c s')) : (proc 5 H 2).Adj x y := by
  -- landing with ℓ = 1 along the path `x, c_s`
  have land1 : ∀ {u : V} {t : ℤ}, Off c u → H.Adj u (cyc hk c t) →
      (proc 5 H 1).Adj u (cyc hk c t) ∧ (proc 5 H 1).Adj u (cyc hk c (t + 2)) ∧
        (proc 5 H 1).Adj u (cyc hk c (t - 2)) := by
    intro u t hu hut
    let a : ℕ → V := fun i => if i = 0 then u else cyc hk c t
    have ha : IsPathFn H 2 a u (cyc hk c t) :=
      { pos := by omega
        start := rfl
        stop := rfl
        adj := fun i hi => by
          have : i = 0 := by omega
          subst this; exact hut
        inj := fun i j hi hj e => by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · rfl
          · exact absurd e (hu.ne hk _).symm
          · exact absurd e.symm (hu.ne hk _).symm
          · rfl }
    have hoff : ∀ i, i < 1 → Off c (a i) := fun i hi => by
      have : i = 0 := by omega
      subst this; exact hu
    rw [proc_succ, proc_zero]
    refine ⟨le_step 5 H hut, ?_, ?_⟩
    · have := mv_land_plus hk hc hcyc (ℓ := 1) le_rfl (by omega) ha hoff
      rwa [show t + ((1 : ℕ) : ℤ) + 1 = t + 2 by push_cast; ring] at this
    · have := mv_land_minus hk hc hcyc (ℓ := 1) le_rfl (by omega) ha hoff
      rwa [show t - ((1 : ℕ) : ℤ) - 1 = t - 2 by push_cast; ring] at this
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) s 0
  obtain ⟨z', hz0', hz1', ez'⟩ := cyc_rep hk (c := c) s' 0
  rw [ez] at hxs
  rw [ez'] at hys
  obtain ⟨x0, x2, xm⟩ := land1 hx hxs
  obtain ⟨y0, y2, ym⟩ := land1 hy hys
  have br : ∀ {A B : ℤ}, (proc 5 H 1).Adj x (cyc hk c A) → (proc 5 H 1).Adj y (cyc hk c B) →
      (B = A - 3 ∨ B = A - 3 + 5 ∨ B = A - 3 - 5 ∨ B = A - 3 + 2 * 5 ∨ B = A - 3 - 2 * 5) →
      (proc 5 H 2).Adj x y := by
    intro A B hA hB e
    rw [cyc_shift hk (x := B) (y := A - 3) (by push_cast; omega)] at hB
    have := mv_bridge_up hk hc (hcyc.proc hk 1) le_rfl hx hy hxy hA hB
    rwa [← proc_succ] at this
  rcases (by omega : z - z' = -4 ∨ z - z' = -3 ∨ z - z' = -2 ∨ z - z' = -1 ∨ z - z' = 0 ∨
      z - z' = 1 ∨ z - z' = 2 ∨ z - z' = 3 ∨ z - z' = 4) with h | h | h | h | h | h | h | h | h
  · exact br x2 y0 (by omega)
  · exact br xm y2 (by omega)
  · exact br x0 y0 (by omega)
  · exact br x2 ym (by omega)
  · exact br x0 y2 (by omega)
  · exact br x2 y0 (by omega)
  · exact br xm y2 (by omega)
  · exact br x0 y0 (by omega)
  · exact br x2 ym (by omega)

end Walk

end Cycbp
