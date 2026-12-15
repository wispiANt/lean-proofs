module

public import FMS1.Support.Even.Upper.NonBip.Fold
import all FMS1.Support.Even.Upper.NonBip.Fold
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/OddWalk.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evn.odd_walk`: in a connected non-bipartite graph any two vertices are joined by an odd walk

Route: `two_colorable_iff_forall_loop_even` gives an odd closed walk at some `z`; with a walk `x → y`, either it
is odd, or `x → z`, the odd loop, `z → x`, then `x → y` is odd. Output as a walk function (`WalkFn`).
-/

namespace Cycbp

universe u

private theorem oddWalk_walkFn_of_walk {V : Type u} {G : SimpleGraph V} {x y : V} (W : G.Walk x y) :
    WalkFn G W.length (fun p => W.getVert p) ∧ W.getVert 0 = x ∧ W.getVert W.length = y :=
  ⟨fun _ hp => W.adj_getVert_succ hp, W.getVert_zero, W.getVert_length⟩

theorem exists_odd_walkFn {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) :
    ∃ (L : ℕ) (u : ℕ → V), Odd L ∧ WalkFn G L u ∧ u 0 = x ∧ u L = y := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnb
  push Not at hnb
  obtain ⟨z, w, hw⟩ := hnb
  rw [Nat.not_even_iff_odd] at hw
  obtain ⟨b⟩ := hconn.preconnected x y
  by_cases hb : Odd b.length
  · obtain ⟨h1, h2, h3⟩ := oddWalk_walkFn_of_walk b
    exact ⟨_, _, hb, h1, h2, h3⟩
  · rw [Nat.not_odd_iff_even] at hb
    obtain ⟨a⟩ := hconn.preconnected x z
    let W := a.append (w.append (a.reverse.append b))
    have hW : Odd W.length := by
      simp only [W, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      obtain ⟨k, hk⟩ := hw
      obtain ⟨m, hm⟩ := hb
      exact ⟨a.length + k + m, by omega⟩
    obtain ⟨h1, h2, h3⟩ := oddWalk_walkFn_of_walk W
    exact ⟨_, _, hW, h1, h2, h3⟩

end Cycbp
