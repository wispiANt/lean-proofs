module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/PathFn.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# Paths as functions ℕ → V

`IsPathFn G k f x y`: the vertices `f 0, f 1, …, f (k-1)` form a simple path in `G` from `x` to `y`.
This is equivalent to `HasKPath G k x y` (`hasKPath_iff`), and keeps all index arithmetic in `ℕ`,
where `omega` works. Also: in a graph on exactly `k` vertices a `k`-vertex path visits every vertex
(`IsPathFn.surj`), and the two path-neighbours of an inner vertex are two distinct neighbours of it
(`IsPathFn.interior`).

Status: 0 `sorry`, 0 `axiom`.
-/

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- `f 0, …, f (k-1)` is a simple path in `G` from `x` to `y` (on `k ≥ 1` vertices). -/
structure IsPathFn (G : SimpleGraph V) (k : ℕ) (f : ℕ → V) (x y : V) : Prop where
  pos : 0 < k
  start : f 0 = x
  stop : f (k - 1) = y
  adj : ∀ i, i + 1 < k → G.Adj (f i) (f (i + 1))
  inj : ∀ i j, i < k → j < k → f i = f j → i = j

/-- A walk through `f i, f (i+1), …, f (i+n)`. -/
theorem exists_walk_fn (f : ℕ → V) : ∀ (n i : ℕ),
    (∀ t, t < n → G.Adj (f (i + t)) (f (i + t + 1))) →
      ∃ p : G.Walk (f i) (f (i + n)), p.support = (List.range (n + 1)).map (fun t => f (i + t))
  | 0, i, _ => ⟨Walk.nil, by simp⟩
  | n + 1, i, h => by
    obtain ⟨p, hp⟩ := exists_walk_fn f n (i + 1) (fun t ht => by
      have e1 : i + 1 + t = i + (t + 1) := by omega
      rw [e1]
      exact h (t + 1) (by omega))
    have h0 : G.Adj (f i) (f (i + 1)) := by simpa using h 0 (by omega)
    refine ⟨(Walk.cons h0 p).copy rfl (congrArg f (by omega)), ?_⟩
    rw [Walk.support_copy, Walk.support_cons, hp, List.range_succ_eq_map (n := n + 1)]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    congr 1
    omega

theorem IsPathFn.hasKPath {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    HasKPath G k x y := by
  obtain ⟨p, hp⟩ := exists_walk_fn (G := G) f (k - 1) 0 (fun t ht => by
    simpa using h.adj t (by omega))
  have hnd : p.support.Nodup := by
    rw [hp]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb e
    simp only [List.mem_range] at ha hb
    have := h.pos
    exact h.inj a b (by omega) (by omega) (by simpa using e)
  have hlen : p.length + 1 = k := by
    rw [← Walk.length_support, hp]
    simp only [List.length_map, List.length_range]
    have := h.pos
    omega
  refine ⟨p.copy h.start (by rw [← h.stop]; congr 1; omega), ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    exact hnd
  · simpa using hlen

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

theorem hasKPath_iff {k : ℕ} {x y : V} :
    HasKPath G k x y ↔ ∃ f : ℕ → V, IsPathFn G k f x y :=
  ⟨HasKPath.exists_isPathFn, fun ⟨_, h⟩ => h.hasKPath⟩

/-- Reversal. -/
theorem IsPathFn.reverse {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    IsPathFn G k (fun i => f (k - 1 - i)) y x where
  pos := h.pos
  start := by simpa using h.stop
  stop := by simpa [Nat.sub_self] using h.start
  adj i hi := by
    have := h.adj (k - 1 - (i + 1)) (by omega)
    rw [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at this
    exact this.symm
  inj i j hi hj e := by
    have := h.inj _ _ (by omega) (by omega) e
    omega

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

/-- On exactly `k` vertices a `k`-vertex path visits every vertex. -/
theorem IsPathFn.surj [Fintype V] {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y)
    (hV : Fintype.card V = k) (v : V) : ∃ i, i < k ∧ f i = v := by
  let g : Fin k → V := fun i => f i
  have hg : Function.Injective g := fun i j e => Fin.ext (h.inj _ _ i.2 j.2 e)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [hV]⟩
  obtain ⟨i, hi⟩ := hb.2 v
  exact ⟨i, i.2, hi⟩

/-- The path-neighbours of an inner vertex are two distinct neighbours of it: if all neighbours of
`f i` lie in `{a, b}`, then `{f (i-1), f (i+1)} = {a, b}`. -/
theorem IsPathFn.interior {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) {i : ℕ}
    (hi0 : 0 < i) (hik : i + 1 < k) {a b : V} (hN : ∀ w, G.Adj (f i) w → w = a ∨ w = b) :
    (f (i - 1) = a ∧ f (i + 1) = b) ∨ (f (i - 1) = b ∧ f (i + 1) = a) := by
  have h1 : G.Adj (f i) (f (i - 1)) := by
    have := h.adj (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    exact this.symm
  have h2 := h.adj i hik
  have hne : f (i - 1) ≠ f (i + 1) := fun e => by
    have := h.inj _ _ (by omega) hik e
    omega
  rcases hN _ h1 with e1 | e1 <;> rcases hN _ h2 with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact absurd (e1.trans e2.symm) hne

end Cycbp
