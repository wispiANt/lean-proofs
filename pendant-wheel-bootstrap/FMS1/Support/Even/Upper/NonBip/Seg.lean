module

public import FMS1.Support.Even.Upper.PathEven
import all FMS1.Support.Even.Upper.PathEven
public import FMS1.Cycbp.Far
import all FMS1.Cycbp.Far

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/Seg.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Proof of `evn.seg`: the even path layer at interior positions of a path of `G`
-/

namespace Cycbp

universe u

theorem adj_seg {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {m : ℕ}
    (hm : 2 * (k - 1) ≤ m) {u : ℕ → V} {p0 : ℕ}
    (hadj : ∀ t, t + 1 < m → G.Adj (u (p0 + t)) (u (p0 + t + 1)))
    (hinj : ∀ s t, s < m → t < m → u (p0 + s) = u (p0 + t) → s = t)
    {a a' i : ℕ} (ha : p0 ≤ a) (haa : a < a') (ha' : a' < p0 + m) (hi : 1 ≤ i)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((a' : ℤ) - a))) :
    (proc k G i).Adj (u a) (u a') := by
  let φf : Fin m → V := fun j => u (p0 + j.val)
  have hφ : Function.Injective φf := fun x y e => Fin.ext (hinj _ _ x.2 y.2 e)
  let φ : Fin m ↪ V := ⟨φf, hφ⟩
  have hle : (SimpleGraph.pathGraph m).map φ ≤ G := by
    intro x y hxy
    rw [SimpleGraph.map_adj] at hxy
    obtain ⟨x, y, hij, rfl, rfl⟩ := hxy
    rw [SimpleGraph.pathGraph_adj] at hij
    change G.Adj (u (p0 + x.val)) (u (p0 + y.val))
    rcases hij with h | h
    · have := hadj x.val (by omega); rwa [add_assoc, h] at this
    · have := hadj y.val (by omega); rw [add_assoc, h] at this; exact this.symm
  let x : Fin m := ⟨a - p0, by omega⟩
  let y : Fin m := ⟨a' - p0, by omega⟩
  have hxy : x.val < y.val := by simp only [x, y]; omega
  have hX' : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by
    have e : ((y.val : ℤ) - x.val) = (a' : ℤ) - a := by
      simp only [x, y]; push_cast [ha, (by omega : p0 ≤ a')]; ring
    rwa [e]
  have hP := PP_adj_of_inSig_even hk heven hm hi hxy hX'
  have h1 := proc_le_proc (k := k) hle i
  rw [proc_map] at h1
  have h2 := h1 ((SimpleGraph.map_adj φ _ _ _).mpr ⟨_, _, hP, rfl, rfl⟩)
  change (proc k G i).Adj (u (p0 + (a - p0))) (u (p0 + (a' - p0))) at h2
  rwa [show p0 + (a - p0) = a by omega, show p0 + (a' - p0) = a' by omega] at h2

end Cycbp
