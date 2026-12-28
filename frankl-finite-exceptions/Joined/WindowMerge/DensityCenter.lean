module

public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.SliceRevealIteration
public import Joined.WindowMerge.TiltExponentialError
public import Joined.WindowMerge.TiltLogMGF

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

private theorem exp_mix (x y a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp ((1-a)*x+a*y) ≤ (1-a)*Real.exp x+a*Real.exp y := by
  let z := (1-a)*x+a*y
  have ht (u : ℝ) : Real.exp z*(u-z+1) ≤ Real.exp u := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg z)).trans_eq ?_
    rw [← Real.exp_add,show z+(u-z)=u by ring]
  have h₁ := mul_le_mul_of_nonneg_left (ht x) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left (ht y) ha
  change Real.exp z ≤ _
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold z
  ring

private theorem normalized_exp_sum {Ω : Type*} [Fintype Ω] (w F : Ω → ℝ) (a : ℝ) :
    (∑ x, w x*Real.exp (F x-a)) ≤ 1 ↔ (∑ x, w x*Real.exp (F x)) ≤ Real.exp a := by
  simp only [Real.exp_sub,← mul_div_assoc,← Finset.sum_div]
  rw [div_le_iff₀ (Real.exp_pos _),one_mul]

private theorem exp_mixture_bound {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (a b t : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : (∑ x, w x*Real.exp (X x)) ≤ Real.exp a)
    (hy : (∑ x, w x*Real.exp (Y x)) ≤ Real.exp b) :
    (∑ x, w x*Real.exp ((1-t)*X x+t*Y x)) ≤ Real.exp ((1-t)*a+t*b) := by
  apply (normalized_exp_sum w (fun x => (1-t)*X x+t*Y x) _).mp
  have hx' := (normalized_exp_sum w X a).mpr hx
  have hy' := (normalized_exp_sum w Y b).mpr hy
  calc
    _ ≤ ∑ x, ((1-t)*(w x*Real.exp (X x-a))+t*(w x*Real.exp (Y x-b))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [show (1-t)*X x+t*Y x-((1-t)*a+t*b)=(1-t)*(X x-a)+t*(Y x-b) by ring]
      exact (mul_le_mul_of_nonneg_left (exp_mix _ _ _ ht ht') (hw x)).trans_eq (by ring)
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hy' ht)).trans_eq (by ring)

private theorem centered_density_mixed_bound {Ω : Type*} [Fintype Ω]
    (w B Z : Ω → ℝ) (t b c d : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : 0 < t) (ht' : t ≤ 1)
    (hup : (∑ x, w x*Real.exp (B x)) ≤ Real.exp b)
    (hsecond : (∑ x, w x*Real.exp (2*B x)) ≤ Real.exp c)
    (hplus : (∑ x, w x*Real.exp ((2/t)*Z x)) ≤ Real.exp d) :
    (∑ x, w x*Real.exp (B x+Z x)) ≤ Real.exp ((1-t)*b+t/2*(c+d)) := by
  have h := exp_mixture_bound w (fun x => 2*B x) (fun x => (2/t)*Z x) c d (1/2)
    hw (by norm_num) (by norm_num) hsecond hplus
  have h' := exp_mixture_bound w B _ b _ t hw ht.le ht' hup h
  have he x : (1-t)*B x+t*((1-1/2)*(2*B x)+1/2*(2/t*Z x)) = B x+Z x := by
    field_simp
    ring
  simp only [he,show (1-t)*b+t*((1-1/2)*c+1/2*d)=(1-t)*b+t/2*(c+d) by ring] at h'
  exact h'

/-- B is the log Gaussian proxy and Z is the centered log density
relative to it. Mass one pins the missing additive constant. -/
theorem finite_density_log_center {Ω : Type*} [Fintype Ω]
    (w B Z : Ω → ℝ) (m t b c d : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : 0 < t) (ht' : t ≤ 1)
    (hmass : (∑ x, w x*Real.exp (B x+Z x+m)) = 1)
    (hlo : Real.exp (-b) ≤ ∑ x, w x*Real.exp (B x))
    (hup : (∑ x, w x*Real.exp (B x)) ≤ Real.exp b)
    (hsecond : (∑ x, w x*Real.exp (2*B x)) ≤ Real.exp c)
    (hplus : (∑ x, w x*Real.exp ((2/t)*Z x)) ≤ Real.exp d)
    (hminus : (∑ x, w x*Real.exp ((2/t)*(-Z x))) ≤ Real.exp d) :
    |m| ≤ 2*b+((1-t)*b+t/2*(c+d)) := by
  let P := (1-t)*b+t/2*(c+d)
  have hb : 0 ≤ b := by
    have := Real.exp_le_exp.mp (hlo.trans hup)
    linarith
  have hp := centered_density_mixed_bound w B Z t b c d hw ht ht' hup hsecond hplus
  have hn := centered_density_mixed_bound w B (fun x => -Z x) t b c d hw ht ht' hup hsecond hminus
  have hm : (∑ x, w x*Real.exp (B x+Z x)) = Real.exp (-m) := by
    calc
      _ = (∑ x, w x*Real.exp (B x+Z x+m))*Real.exp (-m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc,← Real.exp_add,add_neg_cancel_right]
      _ = _ := by rw [hmass,one_mul]
  have hm' : -m ≤ P := Real.exp_le_exp.mp (hm.ge.trans hp)
  have hmid := exp_mixture_bound w (fun x => B x+Z x) (fun x => B x+ -Z x)
    (-m) P (1/2) hw (by norm_num) (by norm_num) hm.le hn
  have he x : (1-1/2)*(B x+Z x)+1/2*(B x+ -Z x) = B x := by ring
  simp only [he] at hmid
  have := Real.exp_le_exp.mp (hlo.trans hmid)
  change |m| ≤ 2*b+P
  rw [abs_le]
  constructor <;> linarith


open Finset in
/-- Relative integer moments on the slice from the swap estimate.
B is the logarithm of the comparison density. Normalization determines the mean correction. -/
theorem slice_density_relative_power {Λ : Type*} [DecidableEq Λ] [Fintype Λ]
    (U : Finset Λ) (k : ℕ) (hk : k < U.card)
    (A B : Finset Λ → ℝ) (v : Λ → ℝ) (L τ t R b c : ℝ) (q : ℕ)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hv : ∀ i ∈ U, |v i| ≤ τ)
    (ht : 0 < t) (ht' : t ≤ 1) (hq : (q:ℝ) < R) (hR : R ≤ 2/t)
    (hθ : (2/t)*(2*L*τ) ≤ 1)
    (hA : ∀ S ∈ U.powersetCard k, 0 < A S)
    (hmass : (𝔼 S ∈ U.powersetCard k, A S) = 1)
    (hlo : Real.exp (-b) ≤ 𝔼 S ∈ U.powersetCard k, Real.exp (B S))
    (hup : (𝔼 S ∈ U.powersetCard k, Real.exp (B S)) ≤ Real.exp b)
    (hsecond : (𝔼 S ∈ U.powersetCard k, Real.exp (2*B S)) ≤ Real.exp c) :
    let F S := Real.log (A S)-B S
    let d := (2/t)^2*L^2*k*((∑ i ∈ U, (v i)^2)/(U.card-k:ℕ))
    let P := 2*b+((1-t)*b+t/2*(c+d))
    (∀ i ∈ U, ∀ j ∈ U, ∀ S ⊆ U, i ∉ S → j ∉ S → S.card+1 = k →
      |F (insert i S)-F (insert j S)| ≤ L*|v i-v j|) →
    (𝔼 S ∈ U.powersetCard k, |A S/Real.exp (B S)-1|^q) ≤
      2*(q.factorial:ℝ)*(R-q)⁻¹^q*Real.exp (d+R*P) := by
  intro F d P hF
  let T := U.powersetCard k
  let w (S : Finset Λ) : ℝ := if S ∈ T then (T.card:ℝ)⁻¹ else 0
  let m := 𝔼 S ∈ T, F S
  let Z S := F S-m
  have hw S : 0 ≤ w S := by unfold w; split <;> positivity
  have hsum (f : Finset Λ → ℝ) : (∑ S, w S*f S) = 𝔼 S ∈ T, f S := by
    rw [expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    simpa only [w,ite_mul,zero_mul,Finset.univ_inter] using
      (Finset.sum_ite_mem Finset.univ T (fun S => (T.card:ℝ)⁻¹*f S))
  have hpos : 0 < 2/t := by positivity
  have h₁ : (∑ S, w S*Real.exp ((2/t)*Z S)) ≤ Real.exp d := by
    rw [hsum]
    exact slice_reveal_mgf U k hk F v L τ (2/t) hL hτ hv hF (by rwa [abs_of_pos hpos])
  have h₂ : (∑ S, w S*Real.exp ((2/t)*(-Z S))) ≤ Real.exp d := by
    rw [hsum]
    have h := slice_reveal_mgf U k hk F v L τ (-(2/t)) hL hτ hv hF
      (by rwa [abs_neg,abs_of_pos hpos])
    simpa only [T,Z,m,neg_sq,mul_neg,neg_mul,d] using h
  have hmass' : (∑ S, w S*Real.exp (B S+Z S+m)) = 1 := by
    rw [hsum]
    refine Eq.trans (expect_congr rfl ?_) hmass
    intro S hS
    rw [show B S+Z S+m=Real.log (A S) by unfold Z F; ring,Real.exp_log (hA S hS)]
  have hm : |m| ≤ P := finite_density_log_center w B Z m t b c d hw ht ht' hmass'
    (by rw [hsum]; exact hlo) (by rw [hsum]; exact hup) (by rw [hsum]; exact hsecond) h₁ h₂
  have hR₀ : 0 < R := lt_of_le_of_lt (by positivity) hq
  have hd : R^2*L^2*k*((∑ i ∈ U, (v i)^2)/(U.card-k:ℕ)) ≤ d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₀.le hR 2) (sq_nonneg _))
      (by positivity)) (by positivity)
  have hr : R*(2*L*τ) ≤ 1 := (mul_le_mul_of_nonneg_right hR (by positivity)).trans hθ
  have hp : (∑ S, w S*Real.exp (R*Z S)) ≤ Real.exp d := by
    rw [hsum]
    exact (slice_reveal_mgf U k hk F v L τ R hL hτ hv hF (by rwa [abs_of_pos hR₀])).trans
      (Real.exp_le_exp.mpr hd)
  have hn : (∑ S, w S*Real.exp (R*(-Z S))) ≤ Real.exp d := by
    rw [hsum]
    have h := slice_reveal_mgf U k hk F v L τ (-R) hL hτ hv hF (by rwa [abs_neg,abs_of_pos hR₀])
    simp only [neg_sq] at h
    simpa only [T,Z,m,mul_neg,neg_mul] using h.trans (Real.exp_le_exp.mpr hd)
  have hshift (G : Finset Λ → ℝ) (a : ℝ) (ha : a ≤ P)
      (hG : (∑ S, w S*Real.exp (R*G S)) ≤ Real.exp d) :
      (∑ S, w S*Real.exp (R*(G S+a))) ≤ Real.exp (d+R*P) := by
    simp only [mul_add,Real.exp_add,← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul hG (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hR₀.le))
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have he := finite_exponential_relative_error w F q (R-q) (Real.exp (d+R*P))
    (sub_pos.mpr hq) hw (by
      rw [sub_add_cancel]
      simpa only [Z,sub_add_cancel] using hshift Z m ((le_abs_self _).trans hm) hp)
    (by
      rw [sub_add_cancel]
      have h := hshift (fun S => -Z S) (-m) ((neg_le_abs _).trans hm) hn
      simpa only [Z,← neg_add,sub_add_cancel] using h)
  rw [hsum] at he
  refine le_trans (le_of_eq (expect_congr rfl ?_)) he
  intro S hS
  simp only [F,Real.exp_sub,Real.exp_log (hA S hS)]

end
end WindowMerge
