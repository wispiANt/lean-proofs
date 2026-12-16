module
public import FK.SquareCoeff
public import FK.SquareScalar
import all Mathlib.Basic.Real.Basic

@[expose] public section
namespace FK.Cert.Tail
open Bi

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
noncomputable section

def same (f g : E) := (short f g).ok

theorem eq_of_same {f g : E} {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) (h : same f g) :
    f.val z = g.val z := by
  simp only [same, short, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨pf,ef⟩ := f.sound z hz h.1.1
  obtain ⟨pg,eg⟩ := g.sound z hz h.1.2
  rw [ef, eg, div_eq_div_iff pf.ne' pg.ne', ← ev_prod, ← ev_prod, h.2]

def f1 (r : Row) (_k : E) := 1+2*r.u+sq r.u
theorem eq1 : same (g1/g0) (f1 row4 K) := by decide +kernel
def f2 (r : Row) (k : E) := -2/ρ k-(t k-d k)+d k*t k-2*r.u/ρ k+sq (D r k)+sq (h r k)-2*D r k*r.u
theorem eq2 : same (g2/g0) (f2 row4 K) := by decide +kernel
def f3 (_r : Row) (k : E) := 1/sq (ρ k)+(t k-d k)/ρ k-d k*t k
theorem eq3 : same (g3/g0) (f3 row4 K) := by decide +kernel
def f4 (r : Row) (k : E) := t k-d k-2*r.C
theorem eq4 : same (g4/g0) (f4 row4 K) := by decide +kernel
def f5 (r : Row) (k : E) := 1-d k*t k-t k+d k-6*R r k*d k+9*sq r.ℓ+6*(1-D r k)*r.ℓ+6*r.j*h r k+18*r.b*(1+r.u)+P3 r k*cap+P4 r k*sq cap
theorem eq5 : same (g5/g0) (f5 row4 K) := by decide +kernel
def f6 (r : Row) (k : E) := 18*r.b*(d k-1/ρ k)
theorem eq6 : same (g6/g0) (f6 row4 K) := by decide +kernel
def f7 (r : Row) (k : E) := 81*sq r.b*H22 k
theorem eq7 : same (g7/g0) (f7 row4 K) := by decide +kernel

theorem gpos : lt 0 g0 := by decide +kernel

private lemma clear_total {a m w X Y J Q S W b b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ}
    (hb : 0 < b) (hY : 0 < Y) (ha : a = X/Y) (hQ : 0 < Q) (hm : m = J/Q)
    (hW : 0 < W) (hw : w = S/W)
    (ht : (((b₁*Y+b₂*X)*Y+b₃*X*X)*Q+b₄*J*Y*Y)*W*W+
      ((b₅*Y+b₆*X)*W + b₇*S*Y)*S*Y*Q < 0) :
    b₁/b+b₂/b*a+b₃/b*a^2+b₄/b*m+(b₅/b+b₆/b*a)*w+b₇/b*w^2 < 0 := by
  rw [ha,hm,hw]
  field_simp
  convert ht using 1 <;> ring

private lemma group {p : Params} {k a M m w : ℝ}
    (hg : (1+2*p.u+p.u^2)+
      (-2/EMC.Cert.ρ k-(EMC.Cert.t k-EMC.Cert.d k)+EMC.Cert.d k*EMC.Cert.t k-
        2*p.u/EMC.Cert.ρ k+(Cert.D p k)^2+(Cert.h p k)^2-2*Cert.D p k*p.u)*a+
      (1/(EMC.Cert.ρ k)^2+(EMC.Cert.t k-EMC.Cert.d k)/EMC.Cert.ρ k-
        EMC.Cert.d k*EMC.Cert.t k)*a^2+
      (EMC.Cert.t k-EMC.Cert.d k-2*p.C)*m+
      ((1-EMC.Cert.d k*EMC.Cert.t k-EMC.Cert.t k+EMC.Cert.d k-
        6*Cert.R p k*EMC.Cert.d k+9*p.ℓ^2+6*(1-Cert.D p k)*p.ℓ+
        6*p.j*Cert.h p k+18*p.b*(1+p.u)+Cert.P3 p k*M+Cert.P4 p k*M^2)+
        18*p.b*(EMC.Cert.d k-1/EMC.Cert.ρ k)*a)*w+
      81*p.b^2*EMC.Cert.H22 k*w^2 < 0) :
    Cert.F p k a M m w < 0 := by
  unfold Cert.F Cert.B2 Cert.c Cert.v
  convert hg using 1
  ring

theorem corner {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) {m w : E} (hm : m.ok) (hw : w.ok)
    (ht : lt (total m w) 0) :
    Cert.F (param row4 z) (K.val z) (A.val z) (cap.val z) (m.val z) (w.val z) < 0 := by
  obtain ⟨hy,ha⟩ := A.sound z hz (by decide +kernel)
  obtain ⟨hq,em⟩ := m.sound z hz hm
  obtain ⟨hW,ew⟩ := w.sound z hz hw
  have h := clear_total (b₁ := g1.val z) (b₂ := g2.val z) (b₃ := g3.val z)
    (b₄ := g4.val z) (b₅ := g5.val z) (b₆ := g6.val z) (b₇ := g7.val z)
    (lt_sound gpos hz) hy ha hq em hW ew (lt_sound ht hz)
  have e1 : g1.val z/g0.val z = (f1 row4 K).val z := eq_of_same hz eq1
  have e2 : g2.val z/g0.val z = (f2 row4 K).val z := eq_of_same hz eq2
  have e3 : g3.val z/g0.val z = (f3 row4 K).val z := eq_of_same hz eq3
  have e4 : g4.val z/g0.val z = (f4 row4 K).val z := eq_of_same hz eq4
  have e5 : g5.val z/g0.val z = (f5 row4 K).val z := eq_of_same hz eq5
  have e6 : g6.val z/g0.val z = (f6 row4 K).val z := eq_of_same hz eq6
  have e7 : g7.val z/g0.val z = (f7 row4 K).val z := eq_of_same hz eq7
  rw [e1,e2,e3,e4,e5,e6,e7] at h
  apply group
  exact h

end
end FK.Cert.Tail
