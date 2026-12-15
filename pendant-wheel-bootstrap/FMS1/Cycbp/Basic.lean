module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Basic.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The C_k-bootstrap process: definitions

* `HasKPath G k x y` : `G` contains a simple path on exactly `k` vertices from `x` to `y`.
* `step k G`          : one round of the C_k-process (all new edges added simultaneously).
* `proc k G i`        : the graph `G_i` after `i` rounds (`proc k G 0 = G`).
* `runTime k G`       : τ_k(G), the least `i` with `G_i = G_{i+1}`.
* `maxRunTime k n`    : M_{C_k}(n), the maximum of τ_k over all graphs on the vertex set `Fin n`.
* `F k`, `r n k`      : F = k² − 4k + 2 and r(n,k) = ⌈log_{k−1}(n + F)⌉, defined as `Nat.clog (k−1) (n+F)`;
                        the equality with the real-logarithm ceiling is `r_eq_ceil_logb` in `LogForm.lean`.

Status: 0 `sorry`, 0 `axiom`.
-/

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `G` contains a simple path on exactly `k` vertices (that is, `k - 1` edges) from `x` to `y`. -/
def HasKPath (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length + 1 = k

theorem HasKPath.symm {G : SimpleGraph V} {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    HasKPath G k y x := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hl⟩

/-- One round of the C_k-bootstrap process: `xy` is an edge of `step k G` iff it is an edge of `G`,
or `x ≠ y` and `G` has a simple path on `k` vertices from `x` to `y` (so that adding `xy` completes
a copy of `C_k`). Every such pair is added in the same round. -/
def step (k : ℕ) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ HasKPath G k x y)
  symm := ⟨fun x y h => by
    rcases h with h | ⟨hne, hp⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.ne_of_adj h rfl
    · exact hne rfl⟩

/-- The C_k-process: `proc k G i` is the graph `G_i` after `i` rounds, `G_0 = G`. -/
def proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  (step k)^[i] G

/-- The running time τ_k(G) = min {i : G_i = G_{i+1}}. (For finite `V` the set is nonempty:
`exists_proc_stable`.) -/
noncomputable def runTime (k : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {i | proc k G i = proc k G (i + 1)}

/-- M_{C_k}(n): the maximum running time over all graphs on `n` labelled vertices. -/
noncomputable def maxRunTime (k n : ℕ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => runTime k G

/-- F = F(k−2, k) = k² − 4k + 2, the Frobenius number of ⟨k−2, k⟩ for odd `k`.
(Natural-number subtraction; it is the true value for `k ≥ 4`, see `F_cast`.) -/
def F (k : ℕ) : ℕ := k ^ 2 - 4 * k + 2

/-- r(n,k) = ⌈log_{k−1}(n + F)⌉, as the least `ρ` with `n + F ≤ (k−1)^ρ` (`Nat.clog`; see `r_le_iff`).
`LogForm.lean` proves `r n k = ⌈Real.logb (k−1) (n+F)⌉₊`, the literal formula. -/
def r (n k : ℕ) : ℕ := Nat.clog (k - 1) (n + F k)

/-! ### Basic facts about the definitions -/

theorem F_cast {k : ℕ} (hk : 4 ≤ k) : (F k : ℤ) = (k : ℤ) ^ 2 - 4 * k + 2 := by
  unfold F
  have : 4 * k ≤ k ^ 2 := by nlinarith
  push_cast [this]
  ring

/-- r(n,k) is the least `ρ` with `n + F ≤ (k−1)^ρ`. -/
theorem r_eq_clog (n k : ℕ) : r n k = Nat.clog (k - 1) (n + F k) := rfl

theorem r_le_iff {n k ρ : ℕ} (hk : 3 ≤ k) : r n k ≤ ρ ↔ n + F k ≤ (k - 1) ^ ρ := by
  rw [r_eq_clog]
  exact Nat.clog_le_iff_le_pow (by omega)

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

/-- τ_k(G) ≤ t as soon as `G_t` is complete. -/
theorem runTime_le_of_top {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = ⊤) : runTime k G ≤ t :=
  runTime_le <| le_antisymm (proc_mono k G (Nat.le_succ t)) (h ▸ le_top)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

/-- The two halves of a formula for M_{C_k}(n). -/
theorem maxRunTime_eq_iff {k n m : ℕ} :
    maxRunTime k n = m ↔
      (∀ G : SimpleGraph (Fin n), runTime k G ≤ m) ∧ ∃ G : SimpleGraph (Fin n), runTime k G = m := by
  constructor
  · rintro rfl
    refine ⟨runTime_le_maxRunTime k, ?_⟩
    obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (SimpleGraph (Fin n)))
      Finset.univ_nonempty (fun G : SimpleGraph (Fin n) => runTime k G)
    exact ⟨G, hG.symm⟩
  · rintro ⟨hle, G, hG⟩
    exact le_antisymm (Finset.sup_le fun G _ => hle G) (hG ▸ runTime_le_maxRunTime k G)

end Cycbp
