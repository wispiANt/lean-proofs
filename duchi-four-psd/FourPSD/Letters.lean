module

public import FourPSD.Values
public import FourPSD.Blocks

@[expose] public section

namespace Four.Cert
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma actA (P : Path E) (i : Fin 6) : v P (tA i) = P.A (v P (dA i)) := by
  fin_cases i <;> first | rfl | exact P.ax.symm | exact P.ar.symm

private lemma actB (P : Path E) (i : Fin 12) : v P (tB i) = P.B (v P (dB i)) := by
  fin_cases i <;> first | rfl | exact P.bu.symm | exact P.bq.symm

private lemma subA (P : Path E) (i : Fin 4) : v P (jA i) = P.A (v P (iA i)) := by
  fin_cases i <;> first | rfl | exact P.ax.symm | exact P.ar.symm

private lemma subB (P : Path E) (i : Fin 8) : v P (jB i) = P.B (v P (iB i)) := by
  fin_cases i <;> first | rfl | exact P.bu.symm | exact P.bq.symm

omit [FiniteDimensional ℝ E] in
private lemma symm {T : E →L[ℝ] E} (h : T.IsPositive) (x y : E) :
    ⟪x, T y⟫ = ⟪y, T x⟫ := by
  rw [← h.inner_left_eq_inner_right, real_inner_comm]

theorem symA (P : Path E) (i j : Fin 6) :
    ev (env P) (e 0 (dA i) (tA j) - e 0 (dA j) (tA i)) = 0 := by
  simp only [ev_sub, ev_e, raw, actA, sub_eq_zero]
  exact congrArg₂ (· + ·) (symm P.hA _ _) (symm P.rev.hA _ _)

theorem symB (P : Path E) (i j : Fin 12) :
    ev (env P) (e 0 (dB i) (tB j) - e 0 (dB j) (tB i)) = 0 := by
  simp only [ev_sub, ev_e, raw, actB, sub_eq_zero]
  exact congrArg₂ (· + ·) (symm P.hB _ _) (symm P.rev.hB _ _)

theorem goodLA (P : Path E) : Good (fun i j => ev (env P) (bLA i j)) := by
  convert (Good.L P.hA P.boundA (fun i => v P (dA i))).add
    (Good.L P.rev.hA P.rev.boundA (fun i => v P.rev (dA i))) using 1
  funext i j
  simp only [bLA, ev_sub, ev_mul, ev_e, raw, actA, Int.cast_ofNat]
  ring

theorem goodLB (P : Path E) : Good (fun i j => ev (env P) (bLB i j)) := by
  convert (Good.L P.hB P.boundB (fun i => v P (dB i))).add
    (Good.L P.rev.hB P.rev.boundB (fun i => v P.rev (dB i))) using 1
  funext i j
  simp only [bLB, ev_sub, ev_mul, ev_e, raw, actB, Int.cast_ofNat]
  ring

theorem goodM1A (P : Path E) : Good (fun i j => ev (env P) (bM1A i j)) := by
  convert (Good.M1 P.hA (fun i => v P (iA i))).add
    (Good.M1 P.rev.hA (fun i => v P.rev (iA i))) using 1
  funext i j
  cases i <;> cases j <;>
    simp [bM1A, blk, block, ev_e, raw, subA]

theorem goodM2A (P : Path E) : Good (fun i j => ev (env P) (bM2A i j)) := by
  convert (Good.M2 P.hA (fun i => v P (iA i))).add
    (Good.M2 P.rev.hA (fun i => v P.rev (iA i))) using 1
  funext i j
  cases i <;> cases j <;>
    simp [bM2A, blk, block, ev_e, raw, subA, pure_norm P.hA, pure_norm P.rev.hA]

theorem goodM1B (P : Path E) : Good (fun i j => ev (env P) (bM1B i j)) := by
  convert (Good.M1 P.hB (fun i => v P (iB i))).add
    (Good.M1 P.rev.hB (fun i => v P.rev (iB i))) using 1
  funext i j
  cases i <;> cases j <;>
    simp [bM1B, blk, block, ev_e, raw, subB]

theorem goodM2B (P : Path E) : Good (fun i j => ev (env P) (bM2B i j)) := by
  convert (Good.M2 P.hB (fun i => v P (iB i))).add
    (Good.M2 P.rev.hB (fun i => v P.rev (iB i))) using 1
  funext i j
  cases i <;> cases j <;>
    simp [bM2B, blk, block, ev_e, raw, subB, pure_norm P.hB, pure_norm P.rev.hB]
end Four.Cert
