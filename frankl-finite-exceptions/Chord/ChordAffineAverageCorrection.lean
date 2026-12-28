module

public import Chord.ChordIntegrationAffine
public import Chord.ChordCurveMomentsIdentity

@[expose] public section

/-! The affine correction term used by Lemma 10 has zero average
against the positive half-line weight. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

noncomputable def curveAffineCorrection (d : ℕ) (p : CurveParameters) (A B s : ℝ) : ℝ :=
  (A+B*|s|)*(curveW d p.1 p.2.2 s-(1-curveJ p.1 p.2.1 s+kernelRatio p.1 s/s))-
    B*|kernelRatio p.1 s|

theorem curveAffineCorrection_eq {d : ℕ} {p : CurveParameters} (hp : p ∈ curveParameterDomain d)
    (pos : Bool) (A B : ℝ) {a : ℝ} (ha : 0 < a) :
    let σ : ℝ := if pos then 1 else -1
    let s := σ*a
    curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2
       (fun s => s*(A+(σ*B)*s)) (fun s => A+2*(σ*B)*s) s =
      σ*(a*curveWeight d p.1 p.2.1 p.2.2 s*curveAffineCorrection d p A B s) := by
  intro σ s
  have hs : s ≠ 0 := by cases pos <;> simp [s,σ,ha.ne']
  have hA : |s| = a := by cases pos <;> simp [s,σ,abs_of_pos ha]
  have hR : kernelRatio p.1 s = σ*|kernelRatio p.1 s| := by
    unfold kernelRatio
    have hg := g_pos p.1 hs
    cases pos
    · simp only [σ,s,Bool.false_eq_true,ite_false,neg_one_mul] at hg ⊢
      have hi : integrand p.1 (-a) < 0 := by
        unfold integrand
        exact mul_neg_of_pos_of_neg (Real.exp_pos _)
          (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
      rw [abs_of_neg (div_neg_of_pos_of_neg hg hi),neg_neg]
    · simp only [σ,s,ite_true,one_mul] at hg ⊢
      have hi : 0 < integrand p.1 a := by
        unfold integrand
        exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha))
      rw [abs_of_pos (div_pos hg hi)]
  let ρ := kernelRatio p.1 s
  let W := curveW d p.1 p.2.2 s
  let J := curveJ p.1 p.2.1 s
  let T := curveWeight d p.1 p.2.1 p.2.2 s
  have hσ : σ*σ = 1 := by cases pos <;> norm_num [σ]
  have hA' : A+(σ*B)*s = A+B*a := by
    change A+(σ*B)*(σ*a) = A+B*a
    rw [show (σ*B)*(σ*a) = (σ*σ)*(B*a) by ring,hσ,one_mul]
  have hρ : σ*ρ = |ρ| := by
    change ρ = σ*|ρ| at hR
    calc
      σ*ρ = σ*(σ*|ρ|) := congrArg (σ*·) hR
      _ = |ρ| := by rw [← mul_assoc,hσ,one_mul]
  have hW : s*(W-(1-J+ρ/s)) = s*(W-1+J)-ρ := by
    rw [mul_sub,mul_add,mul_sub,mul_one,mul_comm s (ρ/s),div_mul_cancel₀ _ hs]
    ring
  rw [curveIntegrationByParts_affine_form]
  change T*((A+(σ*B)*s)*(s*(W-1+J)-ρ)-s*(σ*B)*ρ) =
    σ*(a*T*curveAffineCorrection d p A B s)
  rw [hA',← hW,show s*(σ*B)*ρ = s*B*(σ*ρ) by ring,hρ]
  unfold curveAffineCorrection
  rw [hA]
  change T*((A+B*a)*(s*(W-(1-J+ρ/s)))-s*B*|ρ|) =
    σ*(a*T*((A+B*a)*(W-(1-J+ρ/s))-B*|ρ|))
  change T*((A+B*a)*((σ*a)*(W-(1-J+ρ/s)))-(σ*a)*B*|ρ|) = _
  ring

theorem curveAffineCorrection_integral_eq_zero {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (pos : Bool) (A B : ℝ) :
    let σ : ℝ := if pos then 1 else -1
    ∫ a in Ioi 0, a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
      curveAffineCorrection d p A B (σ*a) = 0 := by
  intro σ
  have hσ : σ ≠ 0 := by cases pos <;> norm_num [σ]
  have h := curve_integration_by_parts_affine hd hp pos A (σ*B)
  change (∫ a in Ioi 0, curveIntegrationByPartsIntegrand d p.1 p.2.1 p.2.2
    (fun s => s*(A+(σ*B)*s)) (fun s => A+2*(σ*B)*s) (σ*a)) = 0 at h
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun _ ha => curveAffineCorrection_eq hp pos A B ha),integral_const_mul,mul_eq_zero] at h
  exact h.resolve_left hσ

end Chord.AnalyticKernel
