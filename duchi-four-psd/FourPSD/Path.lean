module

public import FourPSD.Bounds
public import FourPSD.End
public import FourPSD.Average

@[expose] public section

noncomputable section
namespace Four
open scoped RealInnerProductSpace

/-- A normalized singular path for a hypothetical strict violation of the local bound. -/
structure Path (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  A : E →L[ℝ] E
  B : E →L[ℝ] E
  C : E →L[ℝ] E
  D : E →L[ℝ] E
  x : E
  u : E
  p : E
  s : E
  y : E
  v : E
  q : E
  r : E
  hA : A.IsPositive
  hB : B.IsPositive
  hC : C.IsPositive
  hD : D.IsPositive
  boundA : ‖A‖ ≤ 4
  boundB : ‖B‖ ≤ 4
  boundC : ‖C‖ ≤ 4
  boundD : ‖D‖ ≤ 4
  bad : 4 * F A B C D < 927 + (‖A‖^4 + ‖B‖^4 + ‖C‖^4 + ‖D‖^4) / 4
  ax : A x = u
  bu : B u = p
  cp : C p = s
  ds : D s = y
  dy : D y = v
  cv : C v = q
  bq : B q = r
  ar : A r = x
  xx : ⟪x, x⟫ = 1
  ur : ⟪u, r⟫ = 1
  pq : ⟪p, q⟫ = 1
  sv : ⟪s, v⟫ = 1
  yy : ⟪y, y⟫ = 1

namespace Path
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (P : Path E)

def rev : Path E := by
  refine ⟨P.D,P.C,P.B,P.A,P.y,P.v,P.q,P.r,P.x,P.u,P.p,P.s,
    P.hD,P.hC,P.hB,P.hA,P.boundD,P.boundC,P.boundB,P.boundA,?_,
    P.dy,P.cv,P.bq,P.ar,P.ax,P.bu,P.cp,P.ds,P.yy,?_,?_,?_,P.xx⟩
  · have hf : F P.D P.C P.B P.A = F P.A P.B P.C P.D := by unfold F; ring
    rw [hf]
    linarith only [P.bad]
  · rw [real_inner_comm, P.sv]
  · rw [real_inner_comm, P.pq]
  · rw [real_inner_comm, P.ur]

@[simp] theorem rev_rev : P.rev.rev = P := rfl

def z : ℝ := Real.sqrt (⟪P.u,P.p⟫ / ⟪P.v,P.q⟫)

private lemma products :
    0 < ⟪P.u,P.p⟫ ∧ 0 < ⟪P.v,P.q⟫ ∧
    ⟪P.u,P.p⟫ / ⟪P.v,P.q⟫ ≤ ‖P.A*P.A*P.A*P.B‖ * ‖P.B*P.A*P.B*P.C‖ ∧
    ⟪P.u,P.p⟫ / ⟪P.v,P.q⟫ ≤ ‖P.A*P.A*P.B*P.A‖ * ‖P.B*P.A*P.B*P.C‖ ∧
    1 ≤ ‖P.A*P.A*P.B*P.C‖ * ‖P.D*P.D*P.C*P.B‖ :=
  lemma3 P.hA P.hB P.hC P.hD P.ax P.bu P.cp P.ds P.dy P.cv P.bq P.ar
    P.xx P.ur P.pq P.sv P.yy

theorem zpos : 0 < P.z := Real.sqrt_pos.2 (div_pos P.products.1 P.products.2.1)

theorem zrev : P.rev.z = P.z⁻¹ := by
  change Real.sqrt (⟪P.v,P.q⟫ / ⟪P.u,P.p⟫) = _
  rw [z, ← Real.sqrt_inv, inv_div]

private lemma zsq : P.z^2 = ⟪P.u,P.p⟫ / ⟪P.v,P.q⟫ :=
  Real.sq_sqrt (div_pos P.products.1 P.products.2.1).le

theorem z1 : P.z^2 ≤ ‖P.A*P.A*P.A*P.B‖ * ‖P.B*P.A*P.B*P.C‖ :=
  P.zsq.trans_le P.products.2.2.1

theorem z2 : P.z^2 ≤ ‖P.A*P.A*P.B*P.A‖ * ‖P.B*P.A*P.B*P.C‖ :=
  P.zsq.trans_le P.products.2.2.2.1

theorem z3 : 1 ≤ ‖P.A*P.A*P.B*P.C‖ * ‖P.D*P.D*P.C*P.B‖ := P.products.2.2.2.2

theorem margin : 0 < 3708 + (‖P.A*P.A*P.A*P.A‖ + ‖P.B*P.B*P.B*P.B‖ +
    ‖P.C*P.C*P.C*P.C‖ + ‖P.D*P.D*P.D*P.D‖) - 16 * F P.A P.B P.C P.D := by
  rw [pure_norm P.hA, pure_norm P.hB, pure_norm P.hC, pure_norm P.hD]
  linarith only [P.bad]
end Path
end Four
