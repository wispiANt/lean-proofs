module

public import FMS1.Cycbp.PathFn
import all FMS1.Cycbp.PathFn

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Embed.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The process commutes with embeddings of the vertex set

For an injective map `f : V ↪ W`, the C_k-process of `G.map f` (the copy of `G` on `f(V)`, all other
vertices isolated) is the image of the process of `G`: `proc_map`. Hence `runTime k (G.map f) =
runTime k G` (`runTime_map`). This gives invariance under relabelling and under adding isolated
vertices (a special case of (COMP), FINDINGS R1.0).

Status: 0 `sorry`, 0 `axiom`.
-/

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- A walk of `G.map f` that starts at `f x` is the image of a walk of `G` that starts at `x`. -/
theorem walk_pullback (f : V ↪ W) (G : SimpleGraph V) {a w : W} (p : (G.map f).Walk a w) :
    ∀ x : V, a = f x → ∃ (y : V) (q : G.Walk x y), w = f y ∧ q.support.map f = p.support := by
  induction p with
  | nil => intro x hx; exact ⟨x, .nil, hx, by simp [hx]⟩
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.map_adj] at h
    obtain ⟨a', b, hab, ha, hb⟩ := h
    obtain rfl : a' = x := f.injective (ha.trans hx)
    obtain ⟨y, q, hy, hq⟩ := ih b hb.symm
    exact ⟨y, .cons hab q, hy, by simp [hq, hx]⟩

theorem hasKPath_map_iff (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) (x y : V) :
    HasKPath (G.map f) k (f x) (f y) ↔ HasKPath G k x y := by
  constructor
  · rintro ⟨p, hp, hl⟩
    obtain ⟨y', q, hy, hq⟩ := walk_pullback f G p x rfl
    obtain rfl := f.injective hy.symm
    refine ⟨q, ?_, ?_⟩
    · rw [Walk.isPath_def]
      have := hp.support_nodup
      rw [← hq] at this
      exact this.of_map f
    · have := congrArg List.length hq
      simp only [List.length_map, Walk.length_support] at this
      omega
  · rintro ⟨p, hp, hl⟩
    let φ : G →g G.map f := (SimpleGraph.Embedding.map f G).toHom
    refine ⟨p.map φ, hp.map (f := φ) f.injective, ?_⟩
    exact (congrArg (· + 1) (Walk.length_map φ p)).trans hl

theorem step_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    step k (G.map f) = (step k G).map f := by
  ext a b
  rw [SimpleGraph.map_adj]
  constructor
  · rintro (h | ⟨hne, p, hp, hl⟩)
    · rw [SimpleGraph.map_adj] at h
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      exact ⟨x, y, Or.inl hxy, rfl, rfl⟩
    · have ha : ∃ x, f x = a := by
        cases p with
        | nil => exact absurd rfl hne
        | cons h _ =>
          rw [SimpleGraph.map_adj] at h
          obtain ⟨x, _, _, hx, _⟩ := h
          exact ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, -, rfl, -⟩ := walk_pullback f G p x rfl
      exact ⟨x, y, Or.inr ⟨fun e => hne (by rw [e]),
        (hasKPath_map_iff f G k x y).mp ⟨p, hp, hl⟩⟩, rfl, rfl⟩
  · rintro ⟨x, y, h | ⟨hne, hp⟩, rfl, rfl⟩
    · exact Or.inl ((SimpleGraph.map_adj f G _ _).mpr ⟨x, y, h, rfl, rfl⟩)
    · exact Or.inr ⟨f.injective.ne hne, (hasKPath_map_iff f G k x y).mpr hp⟩

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp
