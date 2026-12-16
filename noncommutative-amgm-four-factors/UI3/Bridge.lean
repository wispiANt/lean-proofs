module
public import UI3.Comparison
public import UI3.Certificate

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

lemma trace_of_identity
    (identity : ∀ {t : ℝ} (a b c : Slot m ℂ t),
      Slot.sym a b c Slot.cert = 2000 * Slot.sym a b c Slot.gap) : TraceBound m n := by
  intro t ht s
  have e : total (fun i j k => Slot.sym (s i) (s j) (s k) Slot.cert) =
      2000 * total (fun i j k => Slot.sym (s i) (s j) (s k) Slot.gap) := by
    simp only [total,off,identity,mul_sum,mul_ite,mul_zero]
  rw [total_sym,total_sym] at e
  obtain ⟨a,b⟩ := total_nn (fun i j k => ((s i).cert_nn (s j) (s k) ht).1)
  refine ⟨by linarith only [e,a],fun z i j k h => ?_⟩
  have y := b (by linarith only [e,z]) i j k h
  have r := ((s i).cert_nn (s j) (s k) ht).2 y
  exact ⟨r.1,r.2.2⟩
