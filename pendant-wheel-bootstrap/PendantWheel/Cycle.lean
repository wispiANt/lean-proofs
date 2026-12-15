module

public import PendantWheel.Rim
public import FMS1.Support.Even.Upper
import all FMS1.Cycbp.Basic

@[expose] public section

/-!
# `M_{C₆}(n) = O(log n)`, from the ported formalization of FMS I, Theorem 1.2

`FMS1/` is ported from github.com/alejlizardi/prove2me-missions (Apache-2.0). Its
`Cycbp.runTime_le_rE` is the upper bound of Fabian–Morris–Szabó, *Slow graph bootstrap
percolation I: Cycles*, Theorem 1.2, for even `k`: every graph on `n` vertices has running time
at most `⌈log_{k−1}(2n + k² − 5k)⌉` for large `n`. A round of the `C₆`-process there adds `xy`
when `x ≠ y` and `G` has a path on six vertices from `x` to `y`. Here that round is shown to be
the round `step C`, and the bound is specialised to `k = 6`.
-/

noncomputable section
open Function
namespace PendantWheel
variable {V : Type} {G : SimpleGraph V} {x y : V}

theorem Chain.kpath {r : I → V} (h : Chain G x y r) : Cycbp.HasKPath G 6 x y := by
  let w : G.Walk (r 0) (r 5) :=
    .cons (h.edge 0 1 (by decide)) (.cons (h.edge 1 2 (by decide)) (.cons (h.edge 2 3 (by decide))
      (.cons (h.edge 3 4 (by decide)) (.cons (h.edge 4 5 (by decide)) .nil))))
  refine ⟨w.copy h.first h.last, ?_, by simp [w]⟩
  rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def]
  simp [w, h.inj.eq_iff]

theorem kpath_chain (p : Cycbp.HasKPath G 6 x y) : ∃ r, Chain G x y r := by
  obtain ⟨w, hw, hl⟩ := p
  refine ⟨fun i => w.getVert i, ?_, by simp, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hw.getVert_injOn (by simp; omega) (by simp; omega) hij)
  · change w.getVert 5 = y
    rw [show 5 = w.length by omega]
    exact w.getVert_length
  · intro i j hij
    rw [← hij]
    exact w.adj_getVert_succ (by omega)

/-- A round of the `C₆`-process here is a round of the ported `C₆`-process. -/
theorem step_C (G : SimpleGraph V) : step C G = Cycbp.step 6 G := by
  ext x y
  constructor
  · rintro (h | ⟨f, w⟩)
    · exact .inl h
    · obtain ⟨s, hs, -⟩ := w.chain
      exact .inr ⟨fun e => absurd (hs.inj (hs.first.trans (e.trans hs.last.symm))) (by decide),
        hs.kpath⟩
  · rintro (h | ⟨-, p⟩)
    · exact .inl h
    · obtain ⟨r, hr⟩ := kpath_chain p
      exact .inr ⟨r, hr.copy⟩

theorem run_C (G : SimpleGraph V) (t : ℕ) : run C G t = Cycbp.proc 6 G t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Cycbp.proc_succ, ← ih, ← step_C]; rfl

theorem tau_C_le [Fintype V] (G : SimpleGraph V) : tau C G ≤ Cycbp.runTime 6 G := by
  rw [tau_le]
  unfold Fixed
  rw [run_C, run_C]
  exact (Cycbp.proc_runTime_stable 6 G).symm

theorem M_C_le : ∃ N, ∀ n ≥ N, M C n ≤ Cycbp.rE n 6 := by
  obtain ⟨N, h⟩ := Cycbp.runTime_le_rE 6 (by norm_num) ⟨3, rfl⟩
  refine ⟨N, fun n hn => ?_⟩
  unfold M
  exact Finset.sup_le fun K _ => (tau_C_le K).trans (h n hn K)

theorem rE_six_le {n : ℕ} (hn : 5 ≤ n) : Cycbp.rE n 6 ≤ 3 * Nat.log 5 n := by
  have pos := Nat.log_pos (by decide : 1 < 5) hn
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 5) n
  have h : Cycbp.rE n 6 ≤ Nat.log 5 n + 2 := by
    unfold Cycbp.rE
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    norm_num
    rw [pow_succ]
    omega
  omega

/-- `M_{C₆}(n) = O(log n)`: FMS I, Theorem 1.2 (upper bound, `k = 6`). -/
theorem cycleUpper : CycleUpper := by
  obtain ⟨N, h⟩ := M_C_le
  exact ⟨3, N + 5, fun n hn => (h n (by omega)).trans (rE_six_le (by omega))⟩

end PendantWheel
