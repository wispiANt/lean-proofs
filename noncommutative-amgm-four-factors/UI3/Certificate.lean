module
public import UI3.Rotations
public import UI3.Gram0
public import UI3.Gram1
public import UI3.Gram2
public import UI3.Gram3
public import UI3.Gram4
public import UI3.Gram5
public import UI3.Gram6
public import UI3.Gram7
public import UI3.Gram8
public import UI3.Gram9

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

namespace Slot
variable {t : ℝ} (a b c : Slot d K t)
def cert :=
  gram0 a.B (b.u + c.u) +
  gram1 a.B (b.u - c.u) +
  gram2 a.h a.J (-b.B + -c.B) (b.u + c.u) (b.v + c.v) +
  gram3 a.h (-b.B - -c.B) (b.u - c.u) (b.v - c.v) +
  gram4 a.u a.J a.k (-b.B + -c.B) (b.h + c.h) (b.u + c.u) (b.v + c.v) +
  gram5 a.u (-b.B - -c.B) (b.h - c.h) (b.u - c.u) (b.v - c.v) +
  gram6 a.v (t • (1 : Mat d K)) a.k a.h a.u a.v (b.k + c.k) (b.h + c.h) (b.u + c.u) (b.v + c.v) +
  gram7 a.v (b.k - c.k) (b.h - c.h) (b.u - c.u) (b.v - c.v) +
  gram8 a.W a.h a.u a.v (b.h + c.h) (b.u + c.u) (b.v + c.v) +
  gram9 a.W (b.h - c.h) (b.u - c.u) (b.v - c.v) + a.extra b

lemma merge {M N : Mat d K} {x y : ℝ} {P Q : Prop}
    (h : Strict M x P) (g : Strict N y Q) : Strict M (x+y) (P ∧ Q) :=
  combine h (show Strict M y Q from g)

lemma cert_nn (ht : 0 ≤ t) : 0 ≤ a.cert b c ∧
    (a.cert b c = 0 → a.v = 0 ∧ a.W*a.u = 0 ∧ b.X*a.u = 0) := by
  have q0 := gram0_strict a.bp (b.u + c.u)
  have q1 := gram1_strict a.bp (b.u - c.u)
  have q2 := gram2_strict a.hp a.J (-b.B + -c.B) (b.u + c.u) (b.v + c.v)
  have q3 := gram3_strict a.hp (-b.B - -c.B) (b.u - c.u) (b.v - c.v)
  have q4 := gram4_strict a.up a.J a.k (-b.B + -c.B) (b.h + c.h) (b.u + c.u) (b.v + c.v)
  have q5 := gram5_strict a.up (-b.B - -c.B) (b.h - c.h) (b.u - c.u) (b.v - c.v)
  have q6 := gram6_strict a.vp (t • (1 : Mat d K)) a.k a.h a.u a.v (b.k + c.k) (b.h + c.h) (b.u + c.u) (b.v + c.v)
  have q7 := gram7_strict a.vp (b.k - c.k) (b.h - c.h) (b.u - c.u) (b.v - c.v)
  have q8 := gram8_strict a.wp a.h a.u a.v (b.h + c.h) (b.u + c.u) (b.v + c.v)
  have q9 := gram9_strict a.wp (b.h - c.h) (b.u - c.u) (b.v - c.v)

  have e := a.extra_nn b ht
  unfold cert
  change 0 ≤ a.extra b at e
  have z := merge (merge (merge (merge (merge (merge (merge (merge
    (merge q0 q1) q2) q3) q4) q5) q6) q7) q8) q9
  refine ⟨add_nonneg z.1 e, fun h => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨_,r⟩,s⟩,v⟩,_⟩,w⟩,_⟩ := z.2 ((add_eq_zero_iff_of_nonneg z.1 e).mp h).1
  refine ⟨conjTranspose_mul_self_eq_zero.mp (by rw [a.adjv]; exact v.2.2.2.2.1),w.2.1,?_⟩
  have i := r.2.2.1
  have j := s.1
  have k := r.2.2.2.1
  have l := s.2.1
  have m : a.u * b.X = 0 := by
    unfold X
    simp only [mul_add,mul_sub,mul_neg] at i j k l ⊢
    apply_fun ((2 : ℝ) • ·) using smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
    simp only [two_smul,smul_zero]
    exact (show _ = -(a.u * -b.B + a.u * -c.B) - (a.u * -b.B - a.u * -c.B) + (a.u * b.h + a.u * c.h) + (a.u * b.h - a.u * c.h) by simp only [mul_neg]; abel).trans (by simp only [mul_neg,i,j,k,l]; abel)
  simpa [X,B,a.adju,b.adjk,b.adjh] using congrArg conjTranspose m

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 100000000 in
lemma certificate :
    sym a b c cert = 2000 * sym a b c gap := by
  unfold sym
  -- Expose the functions under the six-term sum.
  change sym a b c (fun x y z => cert x y z) = 2000 * sym a b c (fun x y z => gap x y z)
  simp (config := {maxSteps := 1000000}) only [cert, gap, score, budget, phi₂, extra, form,
    gram0, gram1, gram2, gram3, gram4, gram5, gram6, gram7, gram8, gram9,
    J,W,X,B,D,conjTranspose_add,conjTranspose_sub,conjTranspose_neg,conjTranspose_smul,
    conjTranspose_one,star_trivial,adjk,adjh,adju,adjv,
    add_mul,mul_add,sub_mul,mul_sub,neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,tr_smul,tr_add,tr_sub,
    show ∀ M : Mat d K, tr (-M) = -tr M by simp [tr],
    sym_add,sym_sub,sym_mul,
    show ∀ f : Slot d K t → Slot d K t → Slot d K t → ℝ,
      sym a b c (fun x y z => -f x y z) = -sym a b c f by intro f; unfold sym; ring]
  simp (config := {maxSteps := 1000000}) only [
    wH0H0H2,wH0H0K0,wH0H0K2,wH0H0U2,wH0H0V2,wH0H1H0,wH0H1H1,wH0H1K0,wH0H1K1,
    wH0H2,wH0H2H0,wH0H2H1,wH0H2H2,wH0H2K0,wH0H2K1,wH0H2K2,wH0H2U0,wH0H2V0,
    wH0K0H2,wH0K0K2,wH0K0U2,wH0K0V2,wH0K1H0,wH0K1H1,wH0K1H2,wH0K1K0,wH0K2,
    wH0K2H0,wH0K2H1,wH0K2H2,wH0K2K0,wH0K2K1,wH0K2K2,wH0K2U0,wH0K2V0,wH0U0H0,
    wH0U0H1,wH0U0H2,wH0U0K0,wH0U0K2,wH0U0U2,wH0U0V2,wH0U2,wH0V0H0,wH0V0H1,
    wH0V0H2,wH0V0K0,wH0V0K2,wH0V0U2,wH0V0V2,wH0V2,wH1,wH1H0,wH1H0H0,
    wH1H0H1,wH1H0H2,wH1H0U0,wH1H0U1,wH1H0U2,wH1H0V0,wH1H0V1,wH1H0V2,wH1H1,
    wH1H2,wH1K0,wH1K0H0,wH1K0H1,wH1K0H2,wH1K0U0,wH1K0U1,wH1K0U2,wH1K0V0,
    wH1K0V1,wH1K0V2,wH1K1,wH1K2,wH1U0,wH1U0H0,wH1U0H1,wH1U0H2,wH1U0K0,
    wH1U0K1,wH1U0K2,wH1U0U0,wH1U0U1,wH1U0U2,wH1U0V0,wH1U0V1,wH1U0V2,wH1U1,
    wH1U2,wH1V0,wH1V0H0,wH1V0H1,wH1V0H2,wH1V0K0,wH1V0K1,wH1V0K2,wH1V0U0,
    wH1V0U1,wH1V0U2,wH1V0V0,wH1V0V1,wH1V0V2,wH1V1,wH1V2,wH2,wH2H0,
    wH2H0H0,wH2H0H1,wH2H0H2,wH2H0U0,wH2H0U1,wH2H0U2,wH2H0V0,wH2H0V1,wH2H0V2,
    wH2H1,wH2H2,wH2K0,wH2K0H0,wH2K0H1,wH2K0H2,wH2K0U0,wH2K0U1,wH2K0U2,
    wH2K0V0,wH2K0V1,wH2K0V2,wH2K1,wH2K2,wH2U0,wH2U0H0,wH2U0H1,wH2U0H2,
    wH2U0K0,wH2U0K1,wH2U0K2,wH2U0U0,wH2U0U1,wH2U0U2,wH2U0V0,wH2U0V1,wH2U0V2,
    wH2U1,wH2U2,wH2V0,wH2V0H0,wH2V0H1,wH2V0H2,wH2V0K0,wH2V0K1,wH2V0K2,
    wH2V0U0,wH2V0U1,wH2V0U2,wH2V0V0,wH2V0V1,wH2V0V2,wH2V1,wH2V2,wK0H0,
    wK0H0H0,wK0H0H2,wK0H0K0,wK0H0K2,wK0H1,wK0H1H0,wK0H1H1,wK0H1H2,wK0H1K0,
    wK0H1K1,wK0H1K2,wK0H1U0,wK0H1V0,wK0H2,wK0H2H0,wK0H2H1,wK0H2H2,wK0H2K0,
    wK0H2K1,wK0H2K2,wK0H2U0,wK0H2V0,wK0K0H0,wK0K0H1,wK0K0H2,wK0K0K2,wK0K1H0,
    wK0K1H1,wK0K1H2,wK0K1K0,wK0K1K1,wK0K2,wK0K2H0,wK0K2H1,wK0K2H2,wK0K2K0,
    wK0K2K1,wK0K2K2,wK0K2U0,wK0K2V0,wK0U0H0,wK0U0H1,wK0U0H2,wK0U0K0,wK0U0K1,
    wK0U0K2,wK0U0U2,wK0U0V2,wK0V0H0,wK0V0H1,wK0V0H2,wK0V0K0,wK0V0K1,wK0V0K2,
    wK0V0U2,wK0V0V2,wK1,wK1H0,wK1H0H0,wK1H0K1,wK1H0K2,wK1H0U0,wK1H0U1,
    wK1H0U2,wK1H0V1,wK1H0V2,wK1H1,wK1H2,wK1K0,wK1K1,wK1K2,wK1U0,
    wK1U0H0,wK1U0H1,wK1U0H2,wK1U0K0,wK1U0K1,wK1U0K2,wK1U0U0,wK1U0U1,wK1U0U2,
    wK1U0V1,wK1U0V2,wK1V0,wK1V0H0,wK1V0H1,wK1V0H2,wK1V0K0,wK1V0K1,wK1V0K2,
    wK1V0U0,wK1V0U1,wK1V0U2,wK1V0V0,wK1V0V1,wK1V0V2,wK2,wK2H0,wK2H0H0,
    wK2H0K1,wK2H0K2,wK2H0U0,wK2H0U1,wK2H0U2,wK2H0V1,wK2H0V2,wK2H1,wK2H2,
    wK2K0,wK2K1,wK2K2,wK2U0,wK2U0H0,wK2U0H1,wK2U0H2,wK2U0K0,wK2U0K1,
    wK2U0K2,wK2U0U0,wK2U0U1,wK2U0U2,wK2U0V1,wK2U0V2,wK2V0,wK2V0H0,wK2V0H1,
    wK2V0H2,wK2V0K0,wK2V0K1,wK2V0K2,wK2V0U0,wK2V0U1,wK2V0U2,wK2V0V0,wK2V0V1,
    wK2V0V2,wU0H0,wU0H0H0,wU0H0H1,wU0H0H2,wU0H0K0,wU0H0K1,wU0H0K2,wU0H0U0,
    wU0H0U1,wU0H0U2,wU0H0V0,wU0H0V1,wU0H0V2,wU0H1,wU0H1H0,wU0H1H1,wU0H1H2,
    wU0H1K0,wU0H1K1,wU0H1K2,wU0H1U0,wU0H1V0,wU0H2,wU0H2H0,wU0H2H1,wU0H2H2,
    wU0H2K0,wU0H2K1,wU0H2K2,wU0H2U0,wU0H2V0,wU0K0,wU0K0H0,wU0K0H1,wU0K0H2,
    wU0K0K0,wU0K0K1,wU0K0K2,wU0K0U0,wU0K0U1,wU0K0U2,wU0K0V0,wU0K0V1,wU0K0V2,
    wU0K1,wU0K1H0,wU0K1H1,wU0K1H2,wU0K1K0,wU0K1K1,wU0K1K2,wU0K1U0,wU0K1V0,
    wU0K2,wU0K2H0,wU0K2H1,wU0K2H2,wU0K2K0,wU0K2K1,wU0K2K2,wU0K2U0,wU0K2V0,
    wU0U0H0,wU0U0H1,wU0U0H2,wU0U0K0,wU0U0K1,wU0U0K2,wU0U0U2,wU0U0V2,wU0U2,
    wU0V0H0,wU0V0H1,wU0V0H2,wU0V0K0,wU0V0K1,wU0V0K2,wU0V0U0,wU0V0U1,wU0V0U2,
    wU0V0V2,wU0V2,wU1H0,wU1H0H0,wU1H0H1,wU1H0H2,wU1H0K1,wU1H0K2,wU1H0U0,
    wU1H0U1,wU1H0U2,wU1H0V0,wU1H0V1,wU1H0V2,wU1H1,wU1H2,wU1K0H0,wU1K0H1,
    wU1K0H2,wU1K0U0,wU1K0U1,wU1K0U2,wU1K0V0,wU1K0V1,wU1K0V2,wU1U0,wU1U0H0,
    wU1U0H1,wU1U0H2,wU1U0K0,wU1U0K1,wU1U0K2,wU1U0U0,wU1U0U1,wU1U0U2,wU1U0V0,
    wU1U0V1,wU1U0V2,wU1U1,wU1U2,wU1V0,wU1V0H0,wU1V0H1,wU1V0H2,wU1V0K0,
    wU1V0K1,wU1V0K2,wU1V0U0,wU1V0U1,wU1V0U2,wU1V0V0,wU1V0V1,wU1V0V2,wU1V1,
    wU1V2,wU2H0,wU2H0H0,wU2H0H1,wU2H0H2,wU2H0K1,wU2H0K2,wU2H0U0,wU2H0U1,
    wU2H0U2,wU2H0V0,wU2H0V1,wU2H0V2,wU2H1,wU2H2,wU2K0H0,wU2K0H1,wU2K0H2,
    wU2K0U0,wU2K0U1,wU2K0U2,wU2K0V0,wU2K0V1,wU2K0V2,wU2U0,wU2U0H0,wU2U0H1,
    wU2U0H2,wU2U0K0,wU2U0K1,wU2U0K2,wU2U0U0,wU2U0U1,wU2U0U2,wU2U0V0,wU2U0V1,
    wU2U0V2,wU2U1,wU2U2,wU2V0,wU2V0H0,wU2V0H1,wU2V0H2,wU2V0K0,wU2V0K1,
    wU2V0K2,wU2V0U0,wU2V0U1,wU2V0U2,wU2V0V0,wU2V0V1,wU2V0V2,wU2V1,wU2V2,
    wV0H0,wV0H0H0,wV0H0H1,wV0H0H2,wV0H0K0,wV0H0K1,wV0H0K2,wV0H0U0,wV0H0U1,
    wV0H0U2,wV0H0V0,wV0H0V1,wV0H0V2,wV0H1,wV0H1H0,wV0H1H1,wV0H1H2,wV0H1K0,
    wV0H1K1,wV0H1K2,wV0H1U0,wV0H1V0,wV0H2,wV0H2H0,wV0H2H1,wV0H2H2,wV0H2K0,
    wV0H2K1,wV0H2K2,wV0H2U0,wV0H2V0,wV0K0,wV0K0H0,wV0K0H1,wV0K0H2,wV0K0K0,
    wV0K0K1,wV0K0K2,wV0K0U0,wV0K0U1,wV0K0U2,wV0K0V0,wV0K0V1,wV0K0V2,wV0K1,
    wV0K1H0,wV0K1H1,wV0K1H2,wV0K1K0,wV0K1K1,wV0K1K2,wV0K1U0,wV0K1V0,wV0K2,
    wV0K2H0,wV0K2H1,wV0K2H2,wV0K2K0,wV0K2K1,wV0K2K2,wV0K2U0,wV0K2V0,wV0U0,
    wV0U0H0,wV0U0H1,wV0U0H2,wV0U0U0,wV0U0U1,wV0U0U2,wV0U0V0,wV0U0V1,wV0U0V2,
    wV0U1,wV0U2,wV0V0H0,wV0V0H1,wV0V0H2,wV0V0K0,wV0V0K1,wV0V0K2,wV0V0U0,
    wV0V0U1,wV0V0U2,wV0V0V2,wV0V2,wV1H0,wV1H0H0,wV1H0H1,wV1H0H2,wV1H0K1,
    wV1H0K2,wV1H0U0,wV1H0U1,wV1H0U2,wV1H0V0,wV1H0V1,wV1H0V2,wV1H1,wV1H2,
    wV1K0H0,wV1K0H1,wV1K0H2,wV1K0U0,wV1K0U1,wV1K0U2,wV1K0V0,wV1K0V1,wV1K0V2,
    wV1U0,wV1U0H0,wV1U0H1,wV1U0H2,wV1U0K0,wV1U0K1,wV1U0K2,wV1U0U0,wV1U0U1,
    wV1U0U2,wV1U0V0,wV1U0V1,wV1U0V2,wV1U1,wV1U2,wV1V0,wV1V0H0,wV1V0H1,
    wV1V0H2,wV1V0K0,wV1V0K1,wV1V0K2,wV1V0U0,wV1V0U1,wV1V0U2,wV1V0V0,wV1V0V1,
    wV1V0V2,wV1V1,wV1V2,wV2H0,wV2H0H0,wV2H0H1,wV2H0H2,wV2H0K1,wV2H0K2,
    wV2H0U0,wV2H0U1,wV2H0U2,wV2H0V0,wV2H0V1,wV2H0V2,wV2H1,wV2H2,wV2K0H0,
    wV2K0H1,wV2K0H2,wV2K0U0,wV2K0U1,wV2K0U2,wV2K0V0,wV2K0V1,wV2K0V2,wV2U0,
    wV2U0H0,wV2U0H1,wV2U0H2,wV2U0K0,wV2U0K1,wV2U0K2,wV2U0U0,wV2U0U1,wV2U0U2,
    wV2U0V0,wV2U0V1,wV2U0V2,wV2U1,wV2U2,wV2V0,wV2V0H0,wV2V0H1,wV2V0H2,
    wV2V0K0,wV2V0K1,wV2V0K2,wV2V0U0,wV2V0U1,wV2V0U2,wV2V0V0,wV2V0V1,wV2V0V2,
    wV2V1,wV2V2,vanish,vanish',vanish₂,vanish₂',sym_zero]
  ring
