module

public import FMS1.Cycbp.Sylvester
import all FMS1.Cycbp.Sylvester
public import FMS1.Cycbp.Embed
import all FMS1.Cycbp.Embed
public import Mathlib.Tactic.LinearCombination

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/PathRound.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The process on paths, every round (paper draft sec_paths.tex; AUDIT_REPORT §3)

`PP k n i` is `P_n^i`: the graph after `i` rounds of the C_k-process started at the path `P_n`
(Mathlib's `pathGraph n`, vertices `0, …, n−1`, edges `{j, j+1}`). b = k − 1.

* `PP1_adj` (Lemma "round 1"): the edges of `P_n^1` are the pairs at difference 1 or b.
* `signed_diff` (Lemma "differences, both orientations"): if `xy` is an edge of `P_n^i`, i ≥ 1, then
  `b^i − (y − x) ∈ Σ` (for both orders of x, y).

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

/-- `P_n^i`. -/
abbrev PP (k n i : ℕ) : SimpleGraph (Fin n) := proc k (pathGraph n) i

/-- A `k`-path given by vertex positions `g 0, …, g (k−1)` (all `< n`). -/
theorem hasKPath_of_vals {n k : ℕ} {G : SimpleGraph (Fin n)} (g : ℕ → ℕ) (hk : 0 < k)
    (hlt : ∀ t, t < k → g t < n)
    (hadj : ∀ t (h : t + 1 < k), G.Adj ⟨g t, hlt t (by omega)⟩ ⟨g (t + 1), hlt _ h⟩)
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath G k x y := by
  let f : ℕ → Fin n := fun t => if h : t < k then ⟨g t, hlt t h⟩ else x
  refine IsPathFn.hasKPath (f := f) ⟨hk, ?_, ?_, ?_, ?_⟩
  · simp only [f, hk, dite_true]; ext; exact hx
  · simp only [f, show k - 1 < k by omega, dite_true]; ext; exact hy
  · intro t ht
    simp only [f, show t < k by omega, ht, dite_true]
    exact hadj t ht
  · intro t₁ t₂ h₁ h₂ e
    simp only [f, h₁, h₂, dite_true] at e
    exact hinj t₁ t₂ h₁ h₂ (congrArg Fin.val e)

/-! ## Round 1 -/

/-- A `k`-path of `P_n` runs straight along the path: its ends differ by `k − 1`. -/
theorem pathGraph_kpath_ends {k n : ℕ} (hk : 2 ≤ k) {x y : Fin n}
    (h : HasKPath (pathGraph n) k x y) :
    y.val = x.val + (k - 1) ∨ x.val = y.val + (k - 1) := by
  obtain ⟨f, hf⟩ := h.exists_isPathFn
  have step : ∀ t, t + 1 < k →
      (f (t + 1)).val = (f t).val + 1 ∨ (f t).val = (f (t + 1)).val + 1 := fun t ht => by
    have := hf.adj t ht
    rw [pathGraph_adj] at this
    omega
  have noback : ∀ t, t + 2 < k → (f (t + 2)).val ≠ (f t).val := fun t ht e => by
    have := hf.inj (t + 2) t (by omega) (by omega) (Fin.ext e)
    omega
  have hx := hf.start
  have hy := hf.stop
  rcases step 0 (by omega) with h0 | h0
  · left
    have key : ∀ t, t < k → (f t).val = (f 0).val + t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h2
        · rfl
        · simpa using h0
        · have a := ih (t - 1) (by omega) (by omega)
          have b := ih (t - 2) (by omega) (by omega)
          have s := step (t - 1) (by omega)
          have nb := noback (t - 2) (by omega)
          rw [show t - 1 + 1 = t by omega] at s
          rw [show t - 2 + 2 = t by omega] at nb
          omega
    rw [← hx, ← hy, key (k - 1) (by omega)]
  · right
    have key : ∀ t, t < k → (f t).val + t = (f 0).val := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h2
        · rfl
        · simpa using h0.symm
        · have a := ih (t - 1) (by omega) (by omega)
          have b := ih (t - 2) (by omega) (by omega)
          have s := step (t - 1) (by omega)
          have nb := noback (t - 2) (by omega)
          rw [show t - 1 + 1 = t by omega] at s
          rw [show t - 2 + 2 = t by omega] at nb
          omega
    have := key (k - 1) (by omega)
    rw [hx, hy] at this
    omega

/-- **Lemma "round 1".** The edges of `P_n^1` are exactly the pairs at difference `1` or `b = k−1`. -/
theorem PP1_adj {k n : ℕ} (hk : 3 ≤ k) {x y : Fin n} :
    (PP k n 1).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ x.val + (k - 1) = y.val ∨ y.val + (k - 1) = x.val) := by
  rw [PP, proc_succ, proc_zero]
  constructor
  · rintro (h | ⟨-, hp⟩)
    · rw [pathGraph_adj] at h; omega
    · have := pathGraph_kpath_ends (by omega) hp; omega
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl (pathGraph_adj.mpr (Or.inl h))
    · exact Or.inl (pathGraph_adj.mpr (Or.inr h))
    · refine Or.inr ⟨fun e => by rw [e] at h; omega, ?_⟩
      exact hasKPath_of_vals (fun t => x.val + t) (by omega) (fun t ht => by omega)
        (fun t ht => pathGraph_adj.mpr (Or.inl (by simp only; omega))) (fun _ _ _ _ e => by omega)
        x y rfl (by omega)
    · refine Or.inr ⟨fun e => by rw [e] at h; omega, ?_⟩
      exact hasKPath_of_vals (fun t => x.val - t) (by omega) (fun t ht => by omega)
        (fun t ht => pathGraph_adj.mpr (Or.inr (by simp only; omega))) (fun _ _ _ _ e => by omega)
        x y rfl (by omega)

/-! ## The signed-difference obstruction -/

/-- **Lemma "differences, both orientations".** If `xy` is an edge of `P_n^i` with `i ≥ 1`, then
`b^i − (y − x) ∈ Σ` (as integers; `x`, `y` in either order). -/
theorem signed_diff {k n : ℕ} (hk5 : 5 ≤ k) :
    ∀ i, 1 ≤ i → ∀ x y : Fin n, (PP k n i).Adj x y →
      InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y h
    rw [PP1_adj (by omega)] at h
    rw [pow_one]
    rcases h with h | h | h | h
    · exact ⟨1, 0, by push_cast; omega⟩
    · exact ⟨0, 1, by push_cast; omega⟩
    · exact ⟨0, 0, by push_cast; omega⟩
    · exact ⟨1, 1, by push_cast; omega⟩
  | succ i hi ih =>
    intro x y h
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    rw [PP, proc_succ] at h
    rcases h with h | ⟨-, hp⟩
    · -- an old edge: b^{i+1} − d = b^i (k−2) + (b^i − d)
      obtain ⟨α, β, hαβ⟩ := ih x y h
      refine ⟨α + (k - 1) ^ i, β, ?_⟩
      push_cast [hk1]
      linear_combination hαβ
    · -- a new edge: y − x is the sum of the b steps of a k-path of P_n^i
      obtain ⟨f, hf⟩ := hp.exists_isPathFn
      have hsum : ((y.val : ℤ) - x.val) =
          ∑ t ∈ Finset.range (k - 1), (((f (t + 1)).val : ℤ) - (f t).val) := by
        rw [Finset.sum_range_sub (fun t => ((f t).val : ℤ)), hf.stop, hf.start]
      have hpow : ((k : ℤ) - 1) ^ (i + 1) =
          ∑ _t ∈ Finset.range (k - 1), ((k : ℤ) - 1) ^ i := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk1, pow_succ]
        ring
      rw [hsum, hpow, ← Finset.sum_sub_distrib]
      exact InSig.sum _ _ (fun t ht => ih (f t) (f (t + 1)) (hf.adj t (by omega)))

/-! ## Reflection `v ↦ n − 1 − v` -/

theorem pathGraph_map_rev (n : ℕ) :
    (pathGraph n).map (Fin.revPerm (n := n)).toEmbedding = pathGraph n := by
  ext u v
  rw [SimpleGraph.map_adj, pathGraph_adj]
  have := u.isLt
  have := v.isLt
  constructor
  · rintro ⟨a, c, h, rfl, rfl⟩
    rw [pathGraph_adj] at h
    have := a.isLt
    have := c.isLt
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro h
    refine ⟨Fin.rev u, Fin.rev v, ?_, by simp, by simp⟩
    rw [pathGraph_adj]
    simp only [Fin.val_rev]
    omega

theorem PP_rev (k n i : ℕ) (x y : Fin n) :
    (PP k n i).Adj (Fin.rev x) (Fin.rev y) ↔ (PP k n i).Adj x y := by
  have h := proc_map (Fin.revPerm (n := n)).toEmbedding (pathGraph n) k i
  rw [pathGraph_map_rev] at h
  constructor
  · intro h'
    rw [PP, h, SimpleGraph.map_adj] at h'
    obtain ⟨a, c, hac, ha, hc⟩ := h'
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_inj] at ha hc
    subst ha
    subst hc
    exact hac
  · intro h'
    rw [PP, h, SimpleGraph.map_adj]
    exact ⟨x, y, h', rfl, rfl⟩

/-! ## Round 2 -/

/-- `e ∈ S_2`: `e = s·b + t` with `0 ≤ s ≤ b`, `t ≡ s (mod 2)`, `|t| ≤ b − s`, `e ≥ 1` (b = k − 1),
written with `t = p − q`, `p + q = b − s` (so every quantity is a natural number). -/
def S2 (k e : ℕ) : Prop :=
  ∃ s p q : ℕ, p + q + s = k - 1 ∧ e + q = s * (k - 1) + p ∧ 1 ≤ e

/-- A `k`-path of `P_n^1` given by positions whose consecutive differences are `±1` or `±b`. -/
theorem PP1_kpath {k n : ℕ} (hk : 3 ≤ k) (g : ℕ → ℕ) (hlt : ∀ t, t < k → g t < n)
    (hstep : ∀ t, t + 1 < k → (g t + 1 = g (t + 1) ∨ g (t + 1) + 1 = g t ∨
      g t + (k - 1) = g (t + 1) ∨ g (t + 1) + (k - 1) = g t))
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath (PP k n 1) k x y :=
  hasKPath_of_vals g (by omega) hlt (fun t h => (PP1_adj hk).mpr (hstep t h)) hinj x y hx hy

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

/-- **Round 2, the upward witness** (cases (S_{≥2}) and (S_1) with room on the right).
For `s ≥ 1`, `p + q + s = b`, `y = x + s·b + p − q` and room `x + p + b ≤ n − 1`:
`x‥x+p, x+p+b‥x+p+b−q, then s−1 steps +b`. -/
theorem path_up {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by
  have hb : 4 ≤ k - 1 := by omega
  have hy := y.isLt
  have hS : (s - 1) * (k - 1) + (k - 1) = s * (k - 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  let g : ℕ → ℕ := fun t =>
    if t ≤ p then x.val + t
    else if t ≤ p + 1 + q then x.val + 2 * p + (k - 1) + 1 - t
    else x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1)
  have g1 : ∀ t, t ≤ p → g t = x.val + t := fun t h => by simp [g, h]
  have g2 : ∀ t, p < t → t ≤ p + 1 + q → g t = x.val + 2 * p + (k - 1) + 1 - t := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, p + 1 + q < t → g t = x.val + p + (k - 1) - q + (t - p - 1 - q) * (k - 1) :=
    fun t h => by simp only [g]; split_ifs <;> omega
  -- the product facts
  have m1 : ∀ t, p + 1 + q < t → k - 1 ≤ (t - p - 1 - q) * (k - 1) := fun t h =>
    Nat.le_mul_of_pos_left _ (by omega)
  have m2 : ∀ t, t < k → (t - p - 1 - q) * (k - 1) ≤ (s - 1) * (k - 1) := fun t h =>
    Nat.mul_le_mul_right _ (by omega)
  have m3 : ∀ t₁ t₂, (t₁ - p - 1 - q) * (k - 1) = (t₂ - p - 1 - q) * (k - 1) →
      t₁ - p - 1 - q = t₂ - p - 1 - q := fun t₁ t₂ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have m4 : ∀ t, p + 1 + q ≤ t →
      (t + 1 - p - 1 - q) * (k - 1) = (t - p - 1 - q) * (k - 1) + (k - 1) := fun t h => by
    rw [show t + 1 - p - 1 - q = (t - p - 1 - q) + 1 by omega, Nat.succ_mul]
  have m0 : (p + 1 + q - p - 1 - q) * (k - 1) = 0 := by
    rw [show p + 1 + q - p - 1 - q = 0 by omega, Nat.zero_mul]
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ p ∨ (p < t ∧ t ≤ p + 1 + q) ∨ p + 1 + q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; have := m2 t ht; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ p ∨ t = p ∨ (p < t ∧ t + 1 ≤ p + 1 + q) ∨ t = p + 1 + q ∨
        p + 1 + q < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]
      have := m4 t (by omega); rw [h] at this ⊢; rw [m0] at this; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; have := m4 t (by omega); omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ p ∨ (p < t₁ ∧ t₁ ≤ p + 1 + q) ∨ p + 1 + q < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ p ∨ (p < t₂ ∧ t₂ ≤ p + 1 + q) ∨ p + 1 + q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; have := m1 t₂ c; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; have := m1 t₁ a; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; have := m3 t₁ t₂ (by omega); omega
  · rcases (by omega : s = 1 ∨ 2 ≤ s) with h | h
    · subst h; rw [g2 (k - 1) (by omega) (by omega)]; omega
    · rw [g3 (k - 1) (by omega), show k - 1 - p - 1 - q = s - 1 by omega]; omega

/-- **Round 2, case (S_0)(I).** `s = 0`, `q ≥ 1` (so `e = p − q`, `p + q = b`); room `x ≥ q − 1` on the
left and `x + b + 1 ≤ n − 1` on the right: `x‥x−(q−1), then +b, up to x+b+1, then −b, up to x+e`. -/
theorem path_S0_I {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t < q then x.val - t else if t ≤ 2 * q then x.val + (k - 1) + 1 + t - 2 * q
    else x.val + t - 2 * q
  have g1 : ∀ t, t < q → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, q ≤ t → t ≤ 2 * q → g t = x.val + (k - 1) + 1 + t - 2 * q := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, 2 * q < t → g t = x.val + t - 2 * q := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 hq) ?_
  · intro t ht
    rcases (by omega : t < q ∨ (q ≤ t ∧ t ≤ 2 * q) ∨ 2 * q < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 < q ∨ t + 1 = q ∨ (q ≤ t ∧ t + 1 ≤ 2 * q) ∨ t = 2 * q ∨ 2 * q < t)
      with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ < q ∨ (q ≤ t₁ ∧ t₁ ≤ 2 * q) ∨ 2 * q < t₁) with a | a | a <;>
    rcases (by omega : t₂ < q ∨ (q ≤ t₂ ∧ t₂ ≤ 2 * q) ∨ 2 * q < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega

/-- **Round 2, case (S_0)(II).** `s = 0`, `q ≥ 1`; `x < q − 1` and `b + p ≤ n`:
`x‥0, then +b, up to b+p−1, then −b, down to x+e`. -/
theorem path_S0_II {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : x.val + 1 < q) (hr : (k - 1) + p ≤ n) : HasKPath (PP k n 1) k x y := by
  let g : ℕ → ℕ := fun t =>
    if t ≤ x.val then x.val - t else if t ≤ x.val + p then (k - 1) + t - x.val - 1
    else 2 * p + x.val - t
  have g1 : ∀ t, t ≤ x.val → g t = x.val - t := fun t h => by simp [g, h]
  have g2 : ∀ t, x.val < t → t ≤ x.val + p → g t = (k - 1) + t - x.val - 1 := fun t h h' => by
    simp only [g]; split_ifs <;> omega
  have g3 : ∀ t, x.val + p < t → g t = 2 * p + x.val - t := fun t h => by
    simp only [g]; split_ifs <;> omega
  refine PP1_kpath (by omega) g ?_ ?_ ?_ x y (g1 0 (by omega)) ?_
  · intro t ht
    rcases (by omega : t ≤ x.val ∨ (x.val < t ∧ t ≤ x.val + p) ∨ x.val + p < t) with h | h | h
    · rw [g1 t h]; omega
    · rw [g2 t h.1 h.2]; omega
    · rw [g3 t h]; omega
  · intro t ht
    rcases (by omega : t + 1 ≤ x.val ∨ t = x.val ∨ (x.val < t ∧ t + 1 ≤ x.val + p) ∨
        t = x.val + p ∨ x.val + p < t) with h | h | h | h | h
    · rw [g1 t (by omega), g1 (t + 1) h]; omega
    · rw [g1 t (by omega), g2 (t + 1) (by omega) (by omega)]; omega
    · rw [g2 t h.1 (by omega), g2 (t + 1) (by omega) h.2]; omega
    · rw [g2 t (by omega) (by omega), g3 (t + 1) (by omega)]; omega
    · rw [g3 t h, g3 (t + 1) (by omega)]; omega
  · intro t₁ t₂ h₁ h₂ e
    rcases (by omega : t₁ ≤ x.val ∨ (x.val < t₁ ∧ t₁ ≤ x.val + p) ∨ x.val + p < t₁) with a | a | a <;>
    rcases (by omega : t₂ ≤ x.val ∨ (x.val < t₂ ∧ t₂ ≤ x.val + p) ∨ x.val + p < t₂) with c | c | c
    · rw [g1 t₁ a, g1 t₂ c] at e; omega
    · rw [g1 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g1 t₁ a, g3 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g1 t₂ c] at e; omega
    · rw [g2 t₁ a.1 a.2, g2 t₂ c.1 c.2] at e; omega
    · rw [g2 t₁ a.1 a.2, g3 t₂ c] at e; omega
    · rw [g3 t₁ a, g1 t₂ c] at e; omega
    · rw [g3 t₁ a, g2 t₂ c.1 c.2] at e; omega
    · rw [g3 t₁ a, g3 t₂ c] at e; omega
  · rw [g3 (k - 1) (by omega)]; omega

/-- Reflection for edges: `xy ∈ P_n^i` iff `(n−1−y)(n−1−x) ∈ P_n^i`. -/
theorem PP_adj_of_rev {k n i : ℕ} {x y : Fin n} (h : (PP k n i).Adj (Fin.rev y) (Fin.rev x)) :
    (PP k n i).Adj x y := ((PP_rev k n i y x).mp h).symm

/-- **Lemma "round 2" (b)+(c), the direction used.** For `n ≥ 2b`, every pair whose difference lies
in `S_2` is an edge of `P_n^2`. -/
theorem PP2_of_S2 {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by
  obtain ⟨s, p, q, hpq, he, he1⟩ := h
  have hy := y.isLt
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  have hrx : (Fin.rev x).val = n - 1 - x.val := by simp [Fin.val_rev]; omega
  have hry : (Fin.rev y).val = n - 1 - y.val := by simp [Fin.val_rev]; omega
  have hner : Fin.rev y ≠ Fin.rev x := fun e => hne (Fin.rev_inj.mp e).symm
  rcases (by omega : 2 ≤ s ∨ s = 1 ∨ s = 0) with hs | rfl | rfl
  · -- (S_{≥2}): no room needed
    have h2 : 2 * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ hs
    exact PP2_of_kpath hne (path_up hk5 (s := s) (p := p) (q := q) (by omega) hpq (by omega)
      (by omega))
  · -- (S_1): room on the right, or (by reflection) on the left
    rw [one_mul] at he
    by_cases hr : x.val + p + (k - 1) < n
    · exact PP2_of_kpath hne (path_up hk5 (s := 1) (p := p) (q := q) le_rfl hpq (by omega) hr)
    · apply PP_adj_of_rev
      exact PP2_of_kpath hner (path_up hk5 (s := 1) (p := p) (q := q) le_rfl hpq
        (by rw [hrx, hry]; omega) (by rw [hry]; omega))
  · rw [zero_mul] at he
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · -- e = b: already an edge of P_n^1
      apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    -- (S_0): e = p − q is even and ≥ 2
    have hpq2 : q + 1 < p := by omega
    -- the four cases (I), (II), (I'), (II'); by reflection assume x ≤ n − 1 − y
    have core : ∀ x' y' : Fin n, x'.val < y'.val → y'.val + q = x'.val + p →
        x'.val ≤ n - 1 - y'.val → (PP k n 2).Adj x' y' := by
      intro x' y' hxy' he' hlm
      have hne' : x' ≠ y' := fun e => by rw [e] at hxy'; omega
      have hy' := y'.isLt
      by_cases hl : q ≤ x'.val + 1
      · exact PP2_of_kpath hne' (path_S0_I hk5 hq (by omega) he' hpq2 hl (by omega))
      · exact PP2_of_kpath hne' (path_S0_II hk5 hq (by omega) he' hpq2 (by omega) (by omega))
    by_cases hlm : x.val ≤ n - 1 - y.val
    · exact core x y hxy (by omega) hlm
    · apply PP_adj_of_rev
      exact core (Fin.rev y) (Fin.rev x) (by rw [hrx, hry]; omega) (by rw [hrx, hry]; omega)
        (by rw [hrx, hry]; omega)

/-! ## Facts about `S_2` -/

/-- **Lemma "facts about S_2" (b).** `{1, …, 2b} ⊆ S_2` (k odd, so b even). -/
theorem S2_of_le {k e : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (h1 : 1 ≤ e)
    (h2 : e ≤ 2 * (k - 1)) : S2 k e := by
  rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
  · by_cases hb : e ≤ k - 1
    · -- s = 0, t = e
      exact ⟨0, (k - 1 + e) / 2, (k - 1 - e) / 2, by omega, by omega, h1⟩
    · -- s = 2, t = e − 2b ≤ 0
      refine ⟨2, (e - (k - 1) - 2) / 2, (3 * (k - 1) - 2 - e) / 2, by omega, by omega, h1⟩
  · -- s = 1, t = e − b
    exact ⟨1, (e - 1) / 2, (2 * (k - 1) - 1 - e) / 2, by omega, by omega, h1⟩

/-- The remark after (eq:S2deficit): for `a + c ≤ b − 1`, `b² − a(k−2) − c·k ∈ S_2`. -/
theorem S2_of_group {k e a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by
  refine ⟨k - 1 - a - c, a, c, by omega, ?_, ?_⟩
  · -- e + c = (b − a − c)·b + a, checked over ℤ
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    have hs : ((k - 1 - a - c : ℕ) : ℤ) = (k : ℤ) - 1 - a - c := by
      omega
    have he' : (e : ℤ) + a * ((k : ℤ) - 2) + c * k = ((k : ℤ) - 1) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) he
      push_cast [hk2, hk1] at this
      linarith
    zify [show a + c ≤ k - 1 by omega, show a ≤ k - 1 by omega, show 1 ≤ k by omega] at hs ⊢
    rw [hs]
    linear_combination he'
  · -- e ≥ 1 since a(k−2) + ck ≤ (b−1)(b+1) = b² − 1
    by_contra h0
    have h0' : e = 0 := by omega
    subst h0'
    have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
      calc a * (k - 2) + c * k ≤ a * k + c * k := by
            have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
        _ = (a + c) * k := by ring
        _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
    have h4 : (k - 2) * k < (k - 1) ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      nlinarith
    omega

/-! ## Building blocks -/

/-- **Lemma "building blocks" (1).** For `n ≥ 2b` and `i ≥ 2`, with `T = b^{i−2}`: if `y − x` is a sum
of exactly `T` elements of `S_2`, then `xy` is an edge of `P_n^i`. -/
theorem block_sum {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y e he hsum
    simp only [Nat.sub_self, pow_zero, Finset.sum_range_one] at he hsum
    obtain ⟨s, p, q, -, -, h1⟩ := he 0 one_pos
    have hxy : x.val < y.val := by omega
    exact PP2_of_S2 hk5 hodd hn hxy (by rw [show y.val - x.val = e 0 by omega]; exact he 0 one_pos)
  | succ i hi ih =>
    intro x y e he hsum
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at he hsum
    have he1 : ∀ j, j < (k - 1) * T → 1 ≤ e j := fun j hj => by
      obtain ⟨_, _, _, -, -, h⟩ := he j hj; exact h
    -- the b + 1 vertices v_t = x + (sum of the first t blocks of T summands)
    let g : ℕ → ℕ := fun t => x.val + ∑ m ∈ Finset.range (t * T), e m
    have gsucc : ∀ t, g (t + 1) = g t + ∑ r ∈ Finset.range T, e (t * T + r) := fun t => by
      simp only [g]
      rw [show (t + 1) * T = t * T + T by ring, Finset.sum_range_add]
      ring
    have block_pos : ∀ t, t < k - 1 → 1 ≤ ∑ r ∈ Finset.range T, e (t * T + r) := fun t ht => by
      have h0 : e (t * T + 0) ≤ ∑ r ∈ Finset.range T, e (t * T + r) :=
        Finset.single_le_sum (f := fun r => e (t * T + r)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hT1)
      have : t * T + 0 < (k - 1) * T := by
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      have := he1 _ this
      omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ k - 1 → g t₁ < g t₂ := by
      intro t₁ t₂ h12 h2
      induction t₂, h12 using Nat.le_induction with
      | base => rw [gsucc]; have := block_pos t₁ (by omega); omega
      | succ t₂ h ih' => rw [gsucc]; have := ih' (by omega); omega
    have gend : g (k - 1) = y.val := hsum
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h le_rfl; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxy : x ≠ y := fun e' => by
      have := gmono 0 (k - 1) (by omega) le_rfl
      simp only [g, zero_mul, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at this
      rw [hsum, e'] at this; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxy, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (fun r => e (t * T + r)) ?_ ?_
      · intro r hr
        apply he
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      · show g t + _ = g (t + 1)
        rw [gsucc]
    · intro t₁ t₂ h₁ h₂ e'
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h (by omega); omega
      · exact h
      · have := gmono t₂ t₁ h (by omega); omega

/-- **Lemma "building blocks" (2).** For `n ≥ 2b` and `i ≥ 2`: every difference `1 ≤ y − x ≤ 2b·b^{i−2}`
is an edge of `P_n^i`. -/
theorem block_small {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val →
      y.val - x.val ≤ 2 * (k - 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y hxy hd
    simp only [Nat.sub_self, pow_zero, mul_one] at hd
    exact PP2_of_S2 hk5 hodd hn hxy (S2_of_le hk5 hodd (by omega) hd)
  | succ i hi ih =>
    intro x y hxy hd
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at hd
    by_cases hsmall : y.val - x.val ≤ 2 * (k - 1) * T
    · exact proc_mono k _ (by omega) (ih x y hxy hsmall)
    -- split d into b parts q or q + 1, with d = b·q + r
    obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = d / (k - 1) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = d % (k - 1) := ⟨_, rfl⟩
    have hdqr : (k - 1) * q + r = d := by rw [hq, hr]; exact Nat.div_add_mod d (k - 1)
    have hrb : r < k - 1 := by rw [hr]; exact Nat.mod_lt _ (by omega)
    have hbT : k - 1 ≤ 2 * (k - 1) * T := by
      have := Nat.mul_le_mul_left (2 * (k - 1)) hT1; omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, Nat.mul_zero] at hdqr
      omega
    -- each part is at most 2bT
    have hq2 : q + (if 0 < r then 1 else 0) ≤ 2 * (k - 1) * T := by
      by_contra hc
      have h3 : 2 * (k - 1) * T + 1 ≤ q + (if 0 < r then 1 else 0) := by omega
      have h4 : (k - 1) * (2 * (k - 1) * T) < d := by
        split_ifs at h3 with hr0
        · have := Nat.mul_le_mul_left (k - 1) (show 2 * (k - 1) * T ≤ q by omega); omega
        · have := Nat.mul_le_mul_left (k - 1) (show 2 * (k - 1) * T + 1 ≤ q by omega)
          rw [Nat.mul_succ] at this; omega
      have h5 : d ≤ (k - 1) * (2 * (k - 1) * T) := by
        have : 2 * (k - 1) * ((k - 1) * T) = (k - 1) * (2 * (k - 1) * T) := by ring
        omega
      omega
    let g : ℕ → ℕ := fun t => x.val + t * q + min t r
    have m1 : ∀ t, (t + 1) * q = t * q + q := fun t => Nat.succ_mul t q
    have gstep : ∀ t, g t < g (t + 1) := fun t => by simp only [g]; have := m1 t; omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → g t₁ < g t₂ := by
      intro t₁ t₂ h12
      induction t₂, h12 using Nat.le_induction with
      | base => exact gstep t₁
      | succ t₂ h ihm => exact lt_trans ihm (gstep t₂)
    have gend : g (k - 1) = y.val := by
      simp only [g]; have : min (k - 1) r = r := by omega
      rw [this]; omega
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxyne : x ≠ y := fun e => by rw [e] at hxy; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxyne, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (gmono t (t + 1) (by omega)) ?_
      show g (t + 1) - g t ≤ 2 * (k - 1) * T
      simp only [g]
      have := m1 t
      split_ifs at hq2 <;> omega
    · intro t₁ t₂ h₁ h₂ e
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h; omega
      · exact h
      · have := gmono t₂ t₁ h; omega

/-- Dealing `α` copies of one generator and `β` of another into `T` groups of at most `B`. -/
theorem distribute (B : ℕ) : ∀ T α β : ℕ, α + β ≤ T * B →
    ∃ a c : ℕ → ℕ, (∀ j, j < T → a j + c j ≤ B) ∧
      ∑ j ∈ Finset.range T, a j = α ∧ ∑ j ∈ Finset.range T, c j = β := by
  intro T
  induction T with
  | zero =>
    intro α β h
    refine ⟨fun _ => 0, fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩ <;>
      simp <;> omega
  | succ T ih =>
    intro α β h
    obtain ⟨a0, ha0⟩ : ∃ a0, a0 = min α B := ⟨_, rfl⟩
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = min β (B - a0) := ⟨_, rfl⟩
    have hle : (α - a0) + (β - c0) ≤ T * B := by
      rw [Nat.succ_mul] at h
      rcases Nat.lt_or_ge (a0 + c0) B with hlt | hge
      · have : a0 = α ∧ c0 = β := by omega
        omega
      · omega
    obtain ⟨a, c, hac, hsa, hsc⟩ := ih (α - a0) (β - c0) hle
    refine ⟨fun j => if j < T then a j else a0, fun j => if j < T then c j else c0, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjT : j < T
      · simp only [hjT, ite_true]; exact hac j hjT
      · simp only [hjT, ite_false]; omega
    · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := a) (fun j hj => by
        simp [Finset.mem_range.mp hj]), hsa]
      simp only [lt_irrefl, ite_false]
      omega
    · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := c) (fun j hj => by
        simp [Finset.mem_range.mp hj]), hsc]
      simp only [lt_irrefl, ite_false]
      omega

/-- `a(k−2) + c·k < b²` when `a + c ≤ b − 1`. -/
theorem group_lt {k a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2) :
    a * (k - 2) + c * k < (k - 1) ^ 2 := by
  have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
    calc a * (k - 2) + c * k ≤ a * k + c * k := by
          have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
      _ = (a + c) * k := by ring
      _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
  have h4 : (k - 2) * k < (k - 1) ^ 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    nlinarith
  omega

/-- **Theorem "paths, every round", sufficiency.** -/
theorem PP_of_inSig {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  set T := (k - 1) ^ (i - 2) with hT
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbi : (k - 1) ^ i = (k - 1) ^ 2 * T := by rw [hT, ← pow_add]; congr 1; omega
  by_cases hsmall : y.val - x.val ≤ 2 * (k - 1) * T
  · exact block_small hk5 hodd hn i hi x y hxy hsmall
  -- the deficit X = b^i − d = α(k−2) + βk, in ℕ
  obtain ⟨α, β, hαβ⟩ := hX
  obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
  have hX : (k - 1) ^ i = d + (α * (k - 2) + β * k) := by
    have : (((k - 1) ^ i : ℕ) : ℤ) = ((d + (α * (k - 2) + β * k) : ℕ) : ℤ) := by
      push_cast [hk1, hk2, hdd, show x.val ≤ y.val by omega]
      linarith
    exact_mod_cast this
  -- α + β ≤ T(b − 1): (α+β)(k−2) ≤ X < T·b·(b−2) < T(b−1)²
  have h3 : 2 * (k - 1) * T < d := by omega
  have hcount : α + β ≤ T * (k - 2) := by
    by_contra hc
    push Not at hc
    rw [hbi] at hX
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    simp only [show j + 5 - 2 = j + 3 by omega, show j + 5 - 1 = j + 4 by omega] at hX hc h3
    have h1 : T * (j + 3) * (j + 3) < (α + β) * (j + 3) := Nat.mul_lt_mul_of_pos_right hc (by omega)
    have h2 : (α + β) * (j + 3) ≤ α * (j + 3) + β * (j + 5) := by nlinarith
    nlinarith
  obtain ⟨a, c, hac, hsa, hsc⟩ := distribute (k - 2) T α β hcount
  have hgl := fun j (hj : j < T) => group_lt hk5 (a := a j) (c := c j) (hac j hj)
  refine block_sum hk5 hodd hn i hi x y (fun j => (k - 1) ^ 2 - (a j * (k - 2) + c j * k))
    (fun j hj => S2_of_group hk5 (hac j hj) (by have := hgl j hj; omega)) ?_
  -- the T elements sum to T·b² − X = d
  have hsum : ∑ j ∈ Finset.range T, ((k - 1) ^ 2 - (a j * (k - 2) + c j * k)) +
      (α * (k - 2) + β * k) = T * (k - 1) ^ 2 := by
    rw [← hsa, ← hsc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j hj => by
        have := hgl j (Finset.mem_range.mp hj)
        show (k - 1) ^ 2 - (a j * (k - 2) + c j * k) + (a j * (k - 2) + c j * k) = (k - 1) ^ 2
        omega), Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hbi, mul_comm] at hX
  rw [← hT]
  omega

/-- **Theorem "paths, every round".** For odd `k ≥ 5`, `n ≥ 2b`, `i ≥ 2` and `x < y`: `xy` is an edge
of `P_n^i` iff `b^i − (y − x) ∈ Σ`. -/
theorem PP_adj_iff {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val) :
    (PP k n i).Adj x y ↔ InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) :=
  ⟨signed_diff hk5 i (by omega) x y, PP_of_inSig hk5 hodd hn hi hxy⟩

/-! ## Corollary "running time of paths" -/

/-- `b² = F + 2b + 1`, i.e. `b² − F = 2k − 1`. -/
theorem sq_eq_F {k : ℕ} (hk5 : 5 ≤ k) : (k - 1) ^ 2 = F k + 2 * (k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 1) ^ 2 = j * j + 8 * j + 16 := by
    rw [show j + 5 - 1 = j + 4 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

/-- **Corollary (a).** For `n ≥ 2b` and `i ≥ 2`: `P_n^i` is complete iff `n ≤ b^i − F`. -/
theorem PP_top_iff {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) : PP k n i = ⊤ ↔ n + F k ≤ (k - 1) ^ i := by
  have hoddk : Odd k := Nat.odd_iff.mpr hodd
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  constructor
  · intro htop
    by_contra hlt
    push Not at hlt
    -- the pair {0, b^i − F} has deficit F ∉ Σ
    have hb2 : (k - 1) ^ 2 ≤ (k - 1) ^ i := Nat.pow_le_pow_right (by omega) hi
    have hsq := sq_eq_F hk5
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨(k - 1) ^ i - F k, by omega⟩
    have hxy : x ≠ y := fun e => by
      have := congrArg Fin.val e; simp only [x, y] at this; omega
    have hadj : (PP k n i).Adj x y := by rw [htop]; exact hxy
    have := signed_diff hk5 i (by omega) x y hadj
    apply not_inSig_F hk5 hoddk
    convert this using 1
    simp only [x, y]
    push_cast [show F k ≤ (k - 1) ^ i by omega, hk1]
    ring
  · intro hle
    ext x y
    simp only [top_adj]
    constructor
    · intro h; exact (PP k n i).ne_of_adj h
    intro hne
    have hx := x.isLt
    have hy := y.isLt
    -- every difference d ≤ n − 1 has deficit ≥ F + 1
    have key : ∀ u v : Fin n, u.val < v.val → (PP k n i).Adj u v := by
      intro u v huv
      have := v.isLt
      refine PP_of_inSig hk5 hodd hn hi huv (inSig_of_gt hk5 hoddk ?_)
      have h' : ((n + F k : ℕ) : ℤ) ≤ (((k - 1) ^ i : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast [hk1] at h'
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key x y h
    · exact (key y x h).symm

/-- **Corollary (b).** For odd `k ≥ 5` and `n ≥ 2k − 2`: `τ_k(P_n) = r(n,k) = ⌈log_{k−1}(n + F)⌉`. -/
theorem tau_path {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    runTime k (pathGraph n) = r n k := by
  set ρ := r n k with hρ
  have hle : n + F k ≤ (k - 1) ^ ρ := (r_le_iff (by omega)).mp le_rfl
  have hsq := sq_eq_F hk5
  -- ρ ≥ 2, since n + F > b
  have hρ2 : 2 ≤ ρ := by
    by_contra h
    have h1 : ρ ≤ 1 := by omega
    have := (r_le_iff (n := n) (by omega)).mp h1
    rw [pow_one] at this
    omega
  have hgt : ¬ n + F k ≤ (k - 1) ^ (ρ - 1) := fun h =>
    absurd ((r_le_iff (by omega)).mpr h) (by omega)
  apply le_antisymm
  · exact runTime_le_of_top ((PP_top_iff hk5 hodd hn hρ2).mpr hle)
  · -- P_n^{ρ−1} is not complete, while P_n^ρ is
    have hne : PP k n (ρ - 1) ≠ ⊤ := by
      rcases (by omega : ρ - 1 = 1 ∨ 2 ≤ ρ - 1) with h | h
      · -- round 1 lacks the difference 2
        rw [h]
        intro htop
        have h2 : (PP k n 1).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
          rw [htop]; simp
        rw [PP1_adj (by omega)] at h2
        simp only at h2
        omega
      · exact fun htop => hgt ((PP_top_iff hk5 hodd hn h).mp htop)
    have := lt_runTime (k := k) (G := pathGraph n) (t := ρ - 1) (by
      rw [show ρ - 1 + 1 = ρ by omega]
      intro e
      exact hne (by rw [PP, e]; exact (PP_top_iff hk5 hodd hn hρ2).mpr hle))
    omega

end Cycbp
