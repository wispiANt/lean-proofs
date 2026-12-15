module

public import FMS1.Cycbp.PathFn
import all FMS1.Cycbp.PathFn

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/Skip.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Proof of `evn.skip`: ends of a path with `(k−1)^i` edges are adjacent at time `i`
-/

namespace Cycbp

universe u

theorem adj_skip {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) {u : ℕ → V} {p : ℕ}
    (hadj : ∀ t, t < (k - 1) ^ i → G.Adj (u (p + t)) (u (p + t + 1)))
    (hinj : ∀ s t, s ≤ (k - 1) ^ i → t ≤ (k - 1) ^ i → u (p + s) = u (p + t) → s = t) :
    (proc k G i).Adj (u p) (u (p + (k - 1) ^ i)) := by
  induction i generalizing p with
  | zero =>
    simp only [pow_zero, proc_zero]
    simpa using hadj 0 (by simp)
  | succ i ih =>
    have hpow : (k - 1) ^ (i + 1) = (k - 1) * (k - 1) ^ i := by rw [pow_succ]; ring
    have hBpos : 0 < (k - 1) ^ i := pow_pos (by omega) i
    rw [hpow] at hadj hinj ⊢
    generalize (k - 1) ^ i = B at hBpos hadj hinj ih ⊢
    have hmul : ∀ s, s ≤ k - 1 → s * B ≤ (k - 1) * B := fun s hs => Nat.mul_le_mul_right B hs
    have hsub : ∀ s, s < k - 1 → (proc k G i).Adj (u (p + s * B)) (u (p + (s + 1) * B)) := by
      intro s hs
      have h1 := hmul (s + 1) hs
      have hsB : (s + 1) * B = s * B + B := by ring
      have := ih (p := p + s * B)
        (fun t ht => by
          rw [add_assoc]
          exact hadj _ (by omega))
        (fun a b ha hb e => by
          rw [add_assoc, add_assoc] at e
          have := hinj (s * B + a) (s * B + b) (by omega) (by omega) e
          omega)
      rwa [add_assoc, ← hsB] at this
    have hpath : IsPathFn (proc k G i) k (fun j => u (p + j * B)) (u p) (u (p + (k - 1) * B)) :=
      { pos := by omega
        start := by simp
        stop := rfl
        adj := fun j hj => hsub j (by omega)
        inj := fun a b ha hb e => by
          have := hinj (a * B) (b * B) (hmul a (by omega)) (hmul b (by omega)) e
          exact Nat.eq_of_mul_eq_mul_right hBpos this }
    rw [proc_succ]
    refine Or.inr ⟨fun e => ?_, hpath.hasKPath⟩
    have := hinj 0 ((k - 1) * B) (by omega) le_rfl (by simpa using e)
    have : 0 < (k - 1) * B := Nat.mul_pos (by omega) hBpos
    omega

end Cycbp
