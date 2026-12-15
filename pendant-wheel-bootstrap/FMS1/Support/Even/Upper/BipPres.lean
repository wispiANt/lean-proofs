module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/BipPres.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Proof of `evu.bip_pres`: bipartiteness is preserved (even `k`)

A 2-colouring of `G` is a proper colouring of every `G_i` (a new edge closes a path on `k` vertices,
i.e. with an odd number `k − 1` of edges, so its ends get different colours).
-/

namespace Cycbp

universe u

/-- Along a walk in a graph properly coloured by `f : V → Bool`, the ends have the same colour
iff the walk has even length. -/
theorem walk_bool_color {V : Type u} {H : SimpleGraph V} (f : V → Bool)
    (hf : ∀ x y, H.Adj x y → f x ≠ f y) :
    ∀ {x y : V} (p : H.Walk x y), (f x = f y ↔ Even p.length)
  | _, _, .nil => by simp
  | _, _, .cons h p => by
      have ih := walk_bool_color f hf p
      have hne := hf _ _ h
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
      revert hne
      generalize f _ = a
      generalize f _ = b
      generalize f _ = d
      cases a <;> cases b <;> cases d <;> simp

theorem proc_coloring {V : Type u} {k : ℕ} (heven : Even k) {G : SimpleGraph V}
    (c : G.Coloring Bool) : ∀ (i : ℕ) (x y : V), (proc k G i).Adj x y → c x ≠ c y := by
  intro i
  induction i with
  | zero => intro x y h; exact c.valid h
  | succ i ih =>
    intro x y h
    rw [proc_succ] at h
    rcases h with h | ⟨_, p, _, hl⟩
    · exact ih x y h
    · intro hxy
      have hev := (walk_bool_color (fun v => c v) ih p).1 hxy
      rw [← hl] at heven
      exact (Nat.even_add_one.1 heven) hev

end Cycbp
