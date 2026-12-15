module

public import FMS1.Cycbp.PathFn
import all FMS1.Cycbp.PathFn
public import FMS1.Support.Even.Upper.Small
import all FMS1.Support.Even.Upper.Small
public import FMS1.Support.Even.Upper.Structure.Core
import all FMS1.Support.Even.Upper.Structure.Core

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.structure`: final graph of a connected graph with a `k`-cycle (Lemma 3.5, even `k`)

`H` connected on at least `k+1` vertices containing a `k`-cycle (a `k`-vertex path `a … b` plus the edge `ab`).
Then any two distinct vertices joined by a walk of odd length are adjacent in `H_{|V|²}`.
(Equivalently: the final graph is complete if `H` is non-bipartite, complete bipartite otherwise.)
-/

namespace Cycbp

universe u

/-- Consecutive residues: `cv (x+1)` is `cv x + 1`, or wraps from `k-1` to `0`. -/
theorem cv_succ_cases {k : ℕ} (hk : 0 < k) (x : ℤ) :
    (cv hk (x + 1)).val = (cv hk x).val + 1 ∨ ((cv hk x).val = k - 1 ∧ (cv hk (x + 1)).val = 0) := by
  have h1 := cv_val hk x
  have h2 := cv_val hk (x + 1)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hn := Int.emod_nonneg x (ne_of_gt hk')
  have hl := Int.emod_lt_of_pos x hk'
  have hd : x % k + k * (x / k) = x := Int.emod_add_mul_ediv x k
  by_cases hc : x % k + 1 < k
  · left
    have e : x + 1 = (x % k + 1) + k * (x / k) := by linarith
    have h3 : (x + 1) % k = x % k + 1 := by
      rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hc]
    rw [h3] at h2
    generalize x % k = r at *
    omega
  · right
    have e : x + 1 = k * (x / k + 1) := by
      have : x % k + 1 = k := by omega
      rw [mul_add, mul_one]; linarith
    have h3 : (x + 1) % k = 0 := by rw [e, Int.mul_emod_right]
    rw [h3] at h2
    generalize x % k = r at *
    omega

theorem adj_of_oddWalk_cycle {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {H : SimpleGraph V} (hconn : H.Connected) (hcard : k + 1 ≤ Fintype.card V)
    {f : ℕ → V} {a b : V} (hf : IsPathFn H k f a b) (hab : H.Adj a b)
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) (hw : Odd w.length) :
    (proc k H (Fintype.card V ^ 2)).Adj x y := by
  have hk0 : 0 < k := by omega
  set S := proc k H (runTime k H) with hS
  have hstab := proc_runTime_stable k H
  have hst : step k S = S := by rw [hS, ← proc_succ]; exact hstab.symm
  have hT : runTime k H ≤ Fintype.card V ^ 2 := by
    refine (runTime_le_choose k H).trans ?_
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hfin : proc k H (Fintype.card V ^ 2) = S := proc_eq_of_stable hstab _ hT
  rw [hfin]
  have hle : H ≤ S := le_proc k H _
  let c : Fin k → V := fun i => f i.val
  have hc : Function.Injective c := fun i j e => Fin.ext (hf.inj _ _ i.2 j.2 e)
  have hcyc : CycOf hk0 c S := by
    intro z
    show S.Adj (f (cv hk0 z).val) (f (cv hk0 (z + 1)).val)
    have hlt := (cv hk0 z).2
    rcases cv_succ_cases hk0 z with h | ⟨h1, h2⟩
    · rw [h]
      exact hle (hf.adj _ (by have := (cv hk0 (z + 1)).2; omega))
    · rw [h1, h2, hf.start, hf.stop]
      exact hle hab.symm
  exact stable_adj_of_oddWalk hk0 hk heven hst (hconn.mono hle) hcard hc hcyc hxy (w.mapLe hle)
    (by rw [SimpleGraph.Walk.length_mapLe]; exact hw)

end Cycbp
