module

public import FiveUniform.Initial
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

section

namespace RankFive

/-- Loads after shifting and scaling. -/
structure CrossSide (R a : ℝ → ℝ) : Prop where
  diffR : Differentiable ℝ R
  diffR' : Differentiable ℝ (deriv R)
  diffa : Differentiable ℝ a
  diffa' : Differentiable ℝ (deriv a)
  origin : R 0 ≤ 0
  zero : a 0 = 0
  nonneg : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a p
  first : ∀ p ∈ Set.Ioo (0 : ℝ) 1, a p ≤ p * deriv a p
  growth : ∀ p ∈ Set.Ioo (0 : ℝ) 1, R p ≤ p * deriv R p
  secondR : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
    p^2 * deriv (deriv R) p ≤ 5 * (p * deriv R p - R p)
  seconda : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
    p^2 * deriv (deriv a) p ≤ 5 * (p * deriv a p - a p)

end RankFive

end

section

open Filter Set Topology
namespace RankFive.Cross

/-- Value and first two derivatives at zero. -/
structure Jet (f : ℝ → ℝ) (y a b : ℝ) : Prop where
  val : f 0 = y
  diff : Differentiable ℝ f
  first : deriv f 0 = a
  second : HasDerivAt (deriv f) b 0

namespace Jet
variable {f g : ℝ → ℝ} {y a b z c d : ℝ}

theorem d1 (h : Jet f y a b) : HasDerivAt f a 0 :=
  (h.diff 0).hasDerivAt.congr_deriv h.first

theorem congr (h : Jet f y a b) (hy : y=z) (ha : a=c) (hb : b=d) :
    Jet f z c d := hy ▸ ha ▸ hb ▸ h

theorem const (x : ℝ) : Jet (fun _ => x) x 0 0 := by
  refine ⟨rfl, differentiable_const _, by simp, ?_⟩
  simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem var : Jet (fun t => t) 0 1 0 := by
  refine ⟨rfl, differentiable_id, by simp, ?_⟩
  simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)

theorem add (h : Jet f y a b) (k : Jet g z c d) :
    Jet (fun t => f t + g t) (y+z) (a+c) (b+d) := by
  refine ⟨by rw [h.val,k.val], h.diff.add k.diff, (h.d1.add k.d1).deriv, ?_⟩
  have he : deriv (fun t => f t + g t) = deriv f + deriv g :=
    funext fun t => ((h.diff t).hasDerivAt.add (k.diff t).hasDerivAt).deriv
  rw [he]
  exact h.second.add k.second

theorem sub (h : Jet f y a b) (k : Jet g z c d) :
    Jet (fun t => f t - g t) (y-z) (a-c) (b-d) := by
  refine ⟨by rw [h.val,k.val], h.diff.sub k.diff, (h.d1.sub k.d1).deriv, ?_⟩
  have he : deriv (fun t => f t - g t) = deriv f - deriv g :=
    funext fun t => ((h.diff t).hasDerivAt.sub (k.diff t).hasDerivAt).deriv
  rw [he]
  exact h.second.sub k.second

theorem mul (h : Jet f y a b) (k : Jet g z c d) :
    Jet (fun t => f t * g t) (y*z) (a*z+y*c) (b*z+2*a*c+y*d) := by
  refine ⟨by rw [h.val,k.val], h.diff.mul k.diff, ?_, ?_⟩
  · exact ((h.d1.mul k.d1).congr_deriv (by rw [h.val,k.val])).deriv
  have he : deriv (fun t => f t * g t) = deriv f * g + f * deriv g :=
    funext fun t => ((h.diff t).hasDerivAt.mul (k.diff t).hasDerivAt).deriv
  rw [he]
  apply ((h.second.mul k.d1).add (h.d1.mul k.second)).congr_deriv
  rw [h.val,k.val,h.first,k.first]
  ring

theorem comp (h : Jet f y a b) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)) :
    Jet (fun t => g (f t)) (g y) (deriv g y*a) (deriv (deriv g) y*a^2+deriv g y*b) := by
  refine ⟨by rw [h.val], hg.comp h.diff, ?_, ?_⟩
  · exact ((hg y).hasDerivAt.comp_of_eq 0 h.d1 h.val.symm).deriv
  have he : deriv (fun t => g (f t)) = (deriv g ∘ f) * deriv f :=
    funext fun t => ((hg (f t)).hasDerivAt.comp t (h.diff t).hasDerivAt).deriv
  rw [he]
  apply (((hg' y).hasDerivAt.comp_of_eq 0 h.d1 h.val.symm).mul h.second).congr_deriv
  rw [Function.comp_apply,h.val,h.first]
  ring

theorem path (p v u : ℝ) :
    Jet (fun t => p + v*t + u/2*t*t) p v u := by
  exact (((const p).add ((const v).mul var)).add (((const (u/2)).mul var).mul var)).congr
    (by ring) (by ring) (by ring)

private theorem lowerLeft (h : Jet f y a b) (ha : 0 < a) : ∀ᶠ t in 𝓝[<] (0 : ℝ), f t < y := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f:=fun t => f t - y) (x₀:=0)
    (by rw [(h.d1.sub_const y).deriv]; exact ha) (by simp [h.val])
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with t ht (ht' : t < 0)
  rw [← sub_neg, ← sign_eq_neg_one_iff, ht, sign_eq_neg_one_iff]
  simpa using ht'

private theorem lowerRight (h : Jet f y a b) (ha : a < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < y := by
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (f:=fun t => f t - y) (x₀:=0)
    (by rw [(h.d1.sub_const y).deriv]; exact ha) (by simp [h.val])
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  rw [← sub_neg, ← sign_eq_neg_one_iff, ht, sign_eq_neg_one_iff]
  exact sub_neg.mpr ht'

private theorem down (h : Jet f y 0 b) (hb : b < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < y := by
  have hj := h.add (((const (-b/4)).mul var).mul var)
  have hm := isLocalMax_of_deriv_deriv_neg
    (by rw [hj.second.deriv]; linarith) (by rw [hj.first]; ring) (hj.diff 0).continuousAt
  filter_upwards [nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  change f t + -b/4*t*t ≤ f 0 + -b/4*0*0 at ht
  rw [h.val] at ht
  have : 0 < -b/4*t*t := by have := neg_pos.mpr hb; positivity
  linarith

theorem minMax (h : Jet f y a b) (k : Jet g y a b)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), y ≤ max (f t) (g t)) :
    a=0 ∧ 0 ≤ b := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · obtain ⟨t,⟨h₁,h₂⟩,h₃⟩ := (((h.lowerRight ha).and (k.lowerRight ha)).and
      (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact absurd (max_lt h₁ h₂) (not_lt.mpr h₃)
  · subst a
    refine ⟨rfl, le_of_not_gt fun hb => ?_⟩
    obtain ⟨t,⟨h₁,h₂⟩,h₃⟩ := (((h.down hb).and (k.down hb)).and
      (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact absurd (max_lt h₁ h₂) (not_lt.mpr h₃)
  · obtain ⟨t,⟨h₁,h₂⟩,h₃⟩ := (((h.lowerLeft ha).and (k.lowerLeft ha)).and
      (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact absurd (max_lt h₁ h₂) (not_lt.mpr h₃)
end Jet
end RankFive.Cross

end

section

namespace RankFive.Cross
open Set

theorem floorAux {x p a b : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (ha : 3/5 < (1-x)*a) (hb : 3/5 < x*b)
    (hs : a/p+b/(1-p) ≤ 24/5) : False := by
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have h : 8 ≤ 1/((1-x)*p) + 1/(x*(1-p)) := by
    field_simp
    linarith only [sq_nonneg (p-x),
      mul_nonneg (mul_nonneg hx0.le hx1.le) (sq_nonneg (1-2*p)),
      mul_nonneg (mul_nonneg hp0.le hp1.le) (sq_nonneg (1-2*x))]
  have h₁ : 3/5 * (1/((1-x)*p)) < a/p := by field_simp; linarith
  have h₂ : 3/5 * (1/(x*(1-p))) < b/(1-p) := by field_simp; linarith
  linarith

theorem cubic {l d τ : ℝ} (hd : 2/5 < d) (hdl : d ≤ 1-l)
    (he : l*(1-l)^2 = 18/5*τ^2) (ht : τ ∈ Icc (0 : ℝ) (15/100)) :
    18/5*τ^2 ≤ d^2*(1-d) := by
  by_cases hs : d ≤ 9/10
  · have h₁ : 0 ≤ d^2 - d/10 - 9/100 := by nlinarith [sq_nonneg (d-2/5)]
    have h₂ : τ^2 ≤ (15/100 : ℝ)^2 := by nlinarith [ht.1,ht.2]
    linarith only [h₂, mul_nonneg (sub_nonneg.mpr hs) h₁]
  · have h₁ : 0 ≤ d^2 - l*d - l*(1-l) := by
      nlinarith [sq_nonneg (d-l), sq_nonneg (1-l), sq_nonneg (l-1/2),sq_nonneg (d-9/10),sq_nonneg (l-(d+1)/2)]
    linarith only [he, mul_nonneg (sub_nonneg.mpr hdl) h₁]

theorem contradiction {d c τ f D u F G : ℝ}
    (hd : 0 < d) (hdf : d ≤ f) (hc : 1 < c)
    (hD : 0 < D) (hDc : D ≤ c)
    (hl : 18/5*τ^2 ≤ d^2*(1-d))
    (hK : f*G-2*F^2 ≤ 144/5*τ^2)
    (h₁ : u*f + D*F = 0)
    (h₂ : 0 ≤ -8*(c-d)*f + 2*u*F+D*G) : False := by
  have hf := hd.trans_le hdf
  have hd1 : d < c := by
    by_contra! h
    have h' := mul_neg_of_pos_of_neg (sq_pos_of_pos hd) (sub_neg.mpr (hc.trans_le h))
    nlinarith [sq_nonneg τ]
  have h₃ : 8 * (c-d) * f^2 ≤ D * (f*G-2*F^2) := by
    linarith only [mul_nonneg hf.le h₂, congrArg (fun z => z*F) h₁]
  have h₄ := mul_le_mul_of_nonneg_left hK hD.le
  have h₅ := mul_le_mul_of_nonneg_right hDc (show 0 ≤ 144/5*τ^2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hl (show 0 ≤ c by linarith)
  have h₇ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdf 2)
    (sub_nonneg.mpr hd1.le)
  linarith only [h₃,h₄,h₅,h₆,h₇,mul_pos (sub_pos.mpr hc) (pow_pos hd 3)]
end RankFive.Cross

end

section

namespace RankFive.Cross

set_option maxHeartbeats 1600000

/-- The homogeneous sum-of-squares certificate. -/
private theorem determinant {w z p q : ℝ}
    (hw : 0 < w) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q)
    (hwz : w+z=1) (hpq : p+q=1) :
    320 * (w*z)^2 * (p*q)^2 ≤
    20 * (w*q^2+z*p^2) * (z*q+w*p)^2 -
      (2*(w*q-z*p)*(z*q+w*p)+3*(w*z)*(q-p))^2/2 := by
  have h : 0 ≤ 18*(w^2-z^2)^2*p^2*q^2 + 30*w*z*p*q*(w*q-z*p)^2
      + 20*w*z*p^2*q^2*(w-z)^2 + 10*w*z*p*q*(w*p-z*q)^2
      + 20*w*z*(w*p^2-z*q^2)^2 + 15/2*w^2*z^2*(q^2-p^2)^2
      + 40*w^2*z^2*p*q*(q-p)^2 := by positivity
  have hh : 320 * (w*z)^2 * (p*q)^2 ≤
      20 * (w+z) * (w*q^2+z*p^2) * (z*q+w*p)^2 -
      (2*(w*q-z*p)*(z*q+w*p)+3*(w*z)*((q-p)*(p+q)))^2/2 := by
    linarith only [h]
  simpa only [hwz, hpq, mul_one] using hh

private theorem completeSquare {s t D J M V F W : ℝ}
    (hJ : 0 < J)
    (hd : 320*s^2*t^2 ≤ 20*D*J^2 - M^2/2) :
    (3*s*t*W-M*F)*V/J - 5*D*V^2 - 2*F^2 ≤ 9/320 * W^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hJ)
  have h := mul_le_mul_of_nonneg_right hd (sq_nonneg V)
  rw [mul_sub, mul_sub, sq J, mul_assoc J J (_ / _), mul_div_cancel₀ _ hJ.ne']
  linarith only [h, sq_nonneg (4*J*F+M*V), sq_nonneg (160*s*t*V-3*J*W)]

private theorem bound {w z p q V a b : ℝ}
    (hw : 0 < w) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q)
    (hwz : w+z=1) (hpq : p+q=1) :
    5*(w*z*(a+b) - (w*q^2+z*p^2)*V)*V - 2*(w*a*q+z*b*p)*V -
      2*(w*a-z*b)^2 ≤ 9/320 * (a/p+b/q)^2 := by
  have hj : 0 < z*q+w*p := by positivity
  have hc := completeSquare (V:=V) (F:=w*a-z*b) (W:=a/p+b/q)
    hj (determinant hw hz hp hq hwz hpq)
  have h1 : 3*(w*z)*(p*q)*(a/p+b/q) -
      (2*(w*q-z*p)*(z*q+w*p)+3*(w*z)*(q-p))*(w*a-z*b) =
      (3*(w*z)*(a+b)-2*(w*q-z*p)*(w*a-z*b))*(z*q+w*p) := by
    field_simp
    obtain rfl : w = 1-z := by linarith
    ring
  have h2 : 3*(w*z)*(a+b)-2*(w*q-z*p)*(w*a-z*b) =
      5*(w*z)*(a+b)-2*(w*a*q+z*b*p) := by
    obtain rfl : w = 1-z := by linarith
    obtain rfl : q = 1-p := by linarith
    ring
  rw [h1, h2, mul_right_comm _ (z*q+w*p), mul_div_cancel_right₀ _ hj.ne'] at hc
  linarith only [hc]

/-- Second derivative bound on a quadratic path with matched first and second jets. -/
theorem curvature {A C U T p q f a b i j v F G : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hf : 0 < f)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : a ≤ p*i) (hj : b ≤ q*j)
    (hU : p^2*U ≤ 5*(p*A-f)) (hT : q^2*T ≤ 5*(q*C-f))
    (hv : (A+C)*v = -(a+b)) (hF : F = a+A*v)
    (hG : (A+C)*G = C*(U*v^2+2*i*v)+A*(T*v^2+2*j*v)) :
    f*G - 2*F^2 ≤ 9/320 * (a/p+b/q)^2 := by
  have hH := add_pos hA hC
  have hv' : 0 ≤ -v := by
    apply neg_nonneg.mpr
    apply le_of_mul_le_mul_left _ hH
    rw [hv, mul_zero]
    linarith
  let w := C/(A+C)
  let z := A/(A+C)
  let V := -f*v/(p*q)
  have hw : 0 < w := by unfold w; positivity
  have hz : 0 < z := by unfold z; positivity
  have hwz : w+z=1 := by unfold w z; field_simp; ring
  have hG' : G = w*(U*v^2+2*i*v)+z*(T*v^2+2*j*v) := by
    unfold w z
    field_simp
    linarith only [hG]
  have hF' : F = w*a-z*b := by
    unfold w z
    rw [hF]
    field_simp
    linarith only [congrArg (fun t => A*t) hv]
  rw [hG', hF']
  refine le_trans ?_ (bound (a:=a) (b:=b) (V:=V) hw hz hp hq hwz hpq)
  refine sub_le_sub ?_ le_rfl
  have he : w*z*(a+b) = -w*A*v := by
    rw [show a+b = -((A+C)*v) by linarith only [hv]]
    unfold w z
    field_simp
  have he' : z*C = w*A := by unfold z w; ring
  rw [he]
  unfold V
  calc
    _ = p^2*U * (f*w*v^2/p^2) + q^2*T * (f*z*v^2/q^2)
        - p*i * (2*f*w*(-v)/p) - q*j * (2*f*z*(-v)/q) := by field_simp; ring
    _ ≤ 5*(p*A-f) * (f*w*v^2/p^2) + 5*(q*C-f) * (f*z*v^2/q^2)
        - a * (2*f*w*(-v)/p) - b * (2*f*z*(-v)/q) := by gcongr
    _ = _ := by
      field_simp
      linarith only [congrArg (fun t => t*v^2*p^2*q) he',
        congrArg (fun t => t*w*A*v^2*p*q) hpq]
end RankFive.Cross

end

section

namespace RankFive.Cross
open Set

noncomputable def barrier (d c x : ℝ) := d + 4*(c-d)*x*(1-x)

theorem barrierBounds {d c x : ℝ} (hd : d ≤ c) (hx : x ∈ Icc (0 : ℝ) 1) :
    d ≤ barrier d c x ∧ barrier d c x ≤ c := by
  unfold barrier
  constructor
  · have hx0 := hx.1
    have hx1 := sub_nonneg.mpr hx.2
    have h := sub_nonneg.mpr hd
    exact le_add_of_nonneg_right (by positivity)
  · linarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (2*x-1))]

/-- The barrier has an interior point of contact. -/
theorem contact (M : ℝ → ℝ → ℝ) (hm : Continuous (Function.uncurry M))
    {l x p : ℝ} (hl : 0 ≤ l)
    (hx : x ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hs : M x p ≤ 1-l)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 2/5 < M y t)
    (he : ∀ y ∈ Icc (0 : ℝ) 1, 1 < M 0 y ∧ 1 < M 1 y ∧ 1 < M y 0 ∧ 1 < M y 1) :
    ∃ d c u v : ℝ, 2/5 < d ∧ d ≤ 1-l ∧ 1 < c ∧ u ∈ Ioo (0 : ℝ) 1 ∧
      v ∈ Ioo (0 : ℝ) 1 ∧ d ≤ M u v ∧
      (∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        barrier d c u * M u v ≤ barrier d c y * M y t) := by
  let S := Icc (0 : ℝ) 1
  have hcomp : IsCompact (S ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  have hne : (S ×ˢ S : Set (ℝ × ℝ)).Nonempty := ⟨(x,p),hx,hp⟩
  obtain ⟨⟨i,j⟩,⟨hi,hj⟩,hmn⟩ := hcomp.exists_isMinOn hne hm.continuousOn
  let d := M i j
  have hd : 2/5 < d := hf i hi j hj
  have hd0 : 0 < d := by linarith
  have hdl : d ≤ 1-l := le_trans (hmn (show (x,p) ∈ S ×ˢ S from ⟨hx,hp⟩)) hs
  let L := fun z : ℝ => min (min (M 0 z) (M 1 z)) (min (M z 0) (M z 1))
  have hL : Continuous L :=
    ((hm.comp (continuous_const.prodMk continuous_id)).min
      (hm.comp (continuous_const.prodMk continuous_id))).min
      ((hm.comp (continuous_id.prodMk continuous_const)).min
        (hm.comp (continuous_id.prodMk continuous_const)))
  have hL1 : ∀ z ∈ S, 1 < L z := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he z hz
    exact lt_min (lt_min h₁ h₂) (lt_min h₃ h₄)
  obtain ⟨k,hk,hk'⟩ := isCompact_Icc.exists_forall_le' hL.continuousOn hL1
  obtain ⟨c,hc,hck⟩ := exists_between hk
  have hdc : d ≤ c := by linarith
  have hcM : Continuous (fun z : ℝ × ℝ => barrier d c z.1 * M z.1 z.2) := by
    refine Continuous.mul ?_ hm
    unfold barrier
    fun_prop
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hmm⟩ := hcomp.exists_isMinOn hne hcM.continuousOn
  change u ∈ S at hu
  change v ∈ S at hv
  have hlow := (barrierBounds hdc hu).1
  have hb : barrier d c u * M u v ≤ c*d :=
    le_trans (hmm (show (i,j) ∈ S ×ˢ S from ⟨hi,hj⟩))
      (mul_le_mul_of_nonneg_right (barrierBounds hdc hi).2 hd0.le)
  have hlt : M u v < k := by
    have hpos : 0 < M u v := by linarith [hf u hu v hv]
    apply lt_of_mul_lt_mul_left _ hd0.le
    calc
      d * M u v ≤ _ := mul_le_mul_of_nonneg_right hlow hpos.le
      _ ≤ c*d := hb
      _ < _ := by rw [mul_comm c]; exact mul_lt_mul_of_pos_left hck hd0
  have hh := (hlt.trans_le (hk' v hv))
  have hh' := (hlt.trans_le (hk' u hu))
  simp only [L,lt_min_iff] at hh hh'
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨hu.1.lt_of_ne (by intro e; exact hh.1.1.ne (by rw [e])),
      hu.2.lt_of_ne (by intro e; exact hh.1.2.ne (by rw [e]))⟩
  have hv' : v ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨hv.1.lt_of_ne (by intro e; exact hh'.2.1.ne (by rw [e])),
      hv.2.lt_of_ne (by intro e; exact hh'.2.2.ne (by rw [e]))⟩
  exact ⟨d,c,u,v,hd,hdl,hc,hu',hv',hmn (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩),
    fun y hy t ht => hmm (show (y,t) ∈ S ×ˢ S from ⟨hy,ht⟩)⟩
end RankFive.Cross

end

section

namespace RankFive
open Set
namespace Cross

private structure Ramp (R : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ R
  diff' : Differentiable ℝ (deriv R)
  zero : R 0 = 0
  nonneg : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ R p
  growth : ∀ p ∈ Ioo (0 : ℝ) 1, R p ≤ p * deriv R p
  second : ∀ p ∈ Ioo (0 : ℝ) 1, p^2 * deriv (deriv R) p ≤ 5 * (p * deriv R p - R p)

private theorem monoRamp {x : ℝ} {j : ℕ} (hx : 0 ≤ x) (hj : j ∈ Icc 1 5) :
    Ramp (fun p => x * p^j) := by
  have h₁ : deriv (fun p : ℝ => x * p^j) =
      fun p => x * ((j:ℝ) * p^(j-1)) := by
    funext p
    simp
  have h₂ : deriv (fun p : ℝ => x * ((j:ℝ) * p^(j-1))) =
      fun p => x * ((j:ℝ) * (((j-1:ℕ):ℝ) * p^(j-1-1))) := by
    funext p
    simp
  obtain ⟨hj1,hj5⟩ := hj
  constructor
  · fun_prop
  · rw [h₁]; fun_prop
  · simp [zero_pow (show j ≠ 0 by omega)]
  · intro p hp
    exact mul_nonneg hx (pow_nonneg hp.1 _)
  · intro p hp
    rw [h₁]
    have h := mul_nonneg hx (pow_nonneg hp.1.le j)
    interval_cases j <;> norm_num at * <;> linarith
  · intro p hp
    rw [h₁,h₂]
    have h := mul_nonneg hx (pow_nonneg hp.1.le j)
    interval_cases j <;> norm_num at * <;> linarith

private theorem sumRamp {ι : Type*} (s : Finset ι) (r : ι → ℝ) (n : ι → ℕ)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ n i ∈ Icc 1 5) :
    Ramp (fun p => ∑ i ∈ s, r i * p ^ n i) := by
  let F : ι → ℝ → ℝ := fun i p => r i * p ^ n i
  have h : ∀ i ∈ s, Ramp (F i) := fun i hi => monoRamp (hr i hi).1 (hr i hi).2
  have h₁ : deriv (fun p => ∑ i ∈ s, F i p) = fun p => ∑ i ∈ s, deriv (F i) p :=
    funext fun p => (HasDerivAt.fun_sum (u:=s) (A:=F)
      (fun i hi => ((h i hi).diff p).hasDerivAt)).deriv
  have h₂ : deriv (fun p => ∑ i ∈ s, deriv (F i) p) =
      fun p => ∑ i ∈ s, deriv (deriv (F i)) p :=
    funext fun p => (HasDerivAt.fun_sum (u:=s) (A:=fun i => deriv (F i))
      (fun i hi => ((h i hi).diff' p).hasDerivAt)).deriv
  change Ramp (fun p => ∑ i ∈ s, F i p)
  constructor
  · exact Differentiable.fun_sum fun i hi => (h i hi).diff
  · rw [h₁]
    exact Differentiable.fun_sum fun i hi => (h i hi).diff'
  · exact Finset.sum_eq_zero fun i hi => (h i hi).zero
  · exact fun p hp => Finset.sum_nonneg fun i hi => (h i hi).nonneg p hp
  · intro p hp
    rw [h₁,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).growth p hp
  · intro p hp
    rw [h₁,h₂,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).second p hp
end Cross

theorem crossSide_sum {ι κ : Type*} (s : Finset ι) (u : Finset κ) (r : ι → ℝ) (a : κ → ℝ)
    (n : ι → ℕ) (m : κ → ℕ) {c : ℝ} (hc : c ≤ 0)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ n i ∈ Icc 1 5) (ha : ∀ i ∈ u, 0 ≤ a i ∧ m i ∈ Icc 1 5) :
    CrossSide (fun p => c + ∑ i ∈ s, r i * p ^ n i) (fun p => ∑ i ∈ u, a i * p ^ m i) := by
  let F := fun p : ℝ => ∑ i ∈ s, r i * p ^ n i
  have h : Cross.Ramp F := Cross.sumRamp s r n hr
  have k := Cross.sumRamp u a m ha
  have h₁ : deriv (fun p => c + F p) = deriv F :=
    funext fun p => (((h.diff p).hasDerivAt.const_add c)).deriv
  refine ⟨(differentiable_const c).add h.diff, ?_, k.diff, k.diff', ?_,
    k.zero, k.nonneg, k.growth, ?_, ?_, k.second⟩
  · rw [h₁]; exact h.diff'
  · change c + F 0 ≤ 0
    simpa only [h.zero, add_zero] using hc
  · intro p hp
    change c+F p ≤ p * deriv (fun x => c + F x) p
    rw [h₁]
    linarith [h.growth p hp]
  · intro p hp
    change p^2 * deriv (deriv (fun x => c+F x)) p ≤ 5*(p*deriv (fun x => c+F x) p - (c+F p))
    rw [h₁]
    linarith [h.second p hp]
end RankFive

end

section

open Set Filter Topology
namespace RankFive.Cross

set_option maxHeartbeats 1200000

noncomputable def load (R a : ℝ → ℝ) (x p : ℝ) := R p + x * a p
noncomputable def high (R B a b : ℝ → ℝ) (x p : ℝ) :=
  max (load R a x p) (load B b (1-x) (1-p))

noncomputable def slope (R a : ℝ → ℝ) (x p : ℝ) := deriv R p + x * deriv a p
noncomputable def second (R a : ℝ → ℝ) (x p : ℝ) :=
  deriv (deriv R) p + x * deriv (deriv a) p

variable {R B a b : ℝ → ℝ} {x p : ℝ}

theorem complement {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1-t ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩

theorem positiveSlope (h : CrossSide R a) (hx : 0 ≤ x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hf : 0 < load R a x p) : 0 < slope R a x p := by
  unfold load at hf
  unfold slope
  apply pos_of_mul_pos_right _ hp.1.le
  linarith only [hf, h.growth p hp, mul_le_mul_of_nonneg_left (h.first p hp) hx]

theorem upper (h : CrossSide R a) (hx : 0 ≤ x) (hp : p ∈ Ioo (0 : ℝ) 1) :
    p^2 * second R a x p ≤ 5*(p*slope R a x p - load R a x p) := by
  unfold slope second load
  linarith only [h.secondR p hp, mul_le_mul_of_nonneg_left (h.seconda p hp) hx]

theorem balanced (hr : CrossSide R a) (hb : CrossSide B b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hf : 0 < high R B a b x p)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, high R B a b x p ≤ high R B a b x t) :
    load R a x p = load B b (1-x) (1-p) := by
  let r := load R a x
  let s := fun t => load B b (1-x) (1-t)
  have dr : HasDerivAt r (slope R a x p) p :=
    (hr.diffR p).hasDerivAt.add ((hr.diffa p).hasDerivAt.const_mul x)
  have ds : HasDerivAt s (slope B b (1-x) (1-p)*(-1)) p :=
    ((hb.diffR (1-p)).hasDerivAt.add ((hb.diffa (1-p)).hasDerivAt.const_mul (1-x))).comp
      p ((hasDerivAt_id' p).const_sub 1)
  have hmin : IsLocalMin (fun t => max (r t) (s t)) p := by
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with t ht using hm t ht
  change 0 < max (r p) (s p) at hf
  rcases lt_trichotomy (r p) (s p) with h|h|h
  · rw [max_eq_right h.le] at hf
    have hs : IsLocalMin s p :=
      hmin.congr ((dr.continuousAt.eventually_lt ds.continuousAt h).mono fun _ ht =>
        max_eq_right ht.le)
    have hp' := positiveSlope hb (complement hx).1.le (complement hp) hf
    linarith only [hp', ds.deriv, hs.deriv_eq_zero]
  · exact h
  · rw [max_eq_left h.le] at hf
    have hs : IsLocalMin r p :=
      hmin.congr ((ds.continuousAt.eventually_lt dr.continuousAt h).mono fun _ ht =>
        max_eq_left ht.le)
    have hp' := positiveSlope hr hx.1.le hp hf
    linarith only [hp', dr.deriv, hs.deriv_eq_zero]

theorem loadJet {X P : ℝ → ℝ} {r v u : ℝ} (h : CrossSide R a)
    (hx : Jet X x r 0) (hp : Jet P p v u) :
    Jet (fun t => load R a (X t) (P t)) (load R a x p)
      (r*a p + slope R a x p*v)
      (second R a x p*v^2 + 2*r*deriv a p*v + slope R a x p*u) := by
  apply ((hp.comp h.diffR h.diffR').add (hx.mul (hp.comp h.diffa h.diffa'))).congr
  · rfl
  · unfold slope; ring
  · unfold slope second; ring

theorem barrierJet {X : ℝ → ℝ} {d c : ℝ} (hx : Jet X x 1 0) :
    Jet (fun t => barrier d c (X t)) (barrier d c x) (4*(c-d)*(1-2*x)) (-8*(c-d)) := by
  apply ((Jet.const d).add (((Jet.const (4*(c-d))).mul hx).mul ((Jet.const 1).sub hx))).congr
  · rfl
  · ring
  · ring
end RankFive.Cross

end

section

open Set Filter Topology
namespace RankFive.Cross

set_option maxHeartbeats 1800000

theorem impossibleAt {R a B b : ℝ → ℝ} {x p d c τ : ℝ}
    (hr : CrossSide R a) (hb : CrossSide B b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hc : 1 < c)
    (hl : 18/5*τ^2 ≤ d^2*(1-d))
    (hdf : d ≤ high R B a b x p)
    (hbud : a p / p + b (1-p) / (1-p) ≤ 32*τ)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        barrier d c x * high R B a b x p ≤ barrier d c y * high R B a b y t) :
    False := by
  have hdc := hd1.trans hc.le
  have hbounds := barrierBounds hdc (Ioo_subset_Icc_self hx)
  have hD := hd.trans_le hbounds.1
  have he := balanced hr hb hx hp (hd.trans_le hdf)
    (fun t ht => le_of_mul_le_mul_left (hm x (Ioo_subset_Icc_self hx) t ht) hD)
  let f := load R a x p
  have he' : high R B a b x p = f := max_eq_left he.ge
  rw [he'] at hdf hm
  have hf := hd.trans_le hdf
  have hf' : 0 < load B b (1-x) (1-p) := he ▸ hf
  let A := slope R a x p
  let C := slope B b (1-x) (1-p)
  let U := second R a x p
  let T := second B b (1-x) (1-p)
  have hq := complement hp
  have hx' := complement hx
  have hA : 0 < A := positiveSlope hr hx.1.le hp hf
  have hC : 0 < C := positiveSlope hb hx'.1.le hq hf'
  have hH := add_pos hA hC
  let v := -(a p+b (1-p))/(A+C)
  let r := U*v^2+2*deriv a p*v
  let s := T*v^2+2*deriv b (1-p)*v
  let u := (s-r)/(A+C)
  let F := a p + A*v
  let G := r + A*u
  have hv : (A+C)*v = -(a p+b (1-p)) := mul_div_cancel₀ _ hH.ne'
  have hu : (A+C)*u = s-r := mul_div_cancel₀ _ hH.ne'
  have hF : F = -b (1-p)-C*v := by unfold F; linarith only [hv]
  have hG : G = s-C*u := by unfold G; linarith only [hu]
  have hG' : (A+C)*G = C*r+A*s := by
    have h1 : G = r+A*u := rfl
    linarith only [congrArg (fun z => C*z) h1,congrArg (fun z => A*z) hG]
  have ha := hr.nonneg p (Ioo_subset_Icc_self hp)
  have hb' := hb.nonneg (1-p) (Ioo_subset_Icc_self hq)
  have hT := upper hb hx'.1.le hq
  rw [← he] at hT
  have hK : f*G-2*F^2 ≤ 144/5*τ^2 := by
    refine le_trans (curvature hA hC hf hp.1 hq.1 (by ring) ha hb'
      (hr.first p hp) (hb.first (1-p) hq) (upper hr hx.1.le hp) hT hv rfl hG') ?_
    have hs := add_nonneg (div_nonneg ha hp.1.le) (div_nonneg hb' hq.1.le)
    linarith only [pow_le_pow_left₀ hs hbud 2]
  let X := fun t : ℝ => x+t
  let P := fun t : ℝ => p+v*t+u/2*t*t
  have hX : Jet X x 1 0 :=
    ((Jet.const x).add Jet.var).congr (by ring) (by ring) (by ring)
  have hP : Jet P p v u := Jet.path p v u
  have hX' : Jet (fun t => 1-X t) (1-x) (-1) 0 :=
    ((Jet.const 1).sub hX).congr rfl (by ring) (by ring)
  have hP' : Jet (fun t => 1-P t) (1-p) (-v) (-u) :=
    ((Jet.const 1).sub hP).congr rfl (by ring) (by ring)
  have jr : Jet (fun t => load R a (X t) (P t)) f F G := by
    apply (loadJet hr hX hP).congr
    · rfl
    · unfold F A; ring
    · unfold G r U A; ring
  have jb : Jet (fun t => load B b (1-X t) (1-P t)) f F G := by
    apply (loadJet hb hX' hP').congr
    · exact he.symm
    · rw [hF]; unfold C; ring
    · rw [hG]; unfold s T C; ring
  have jD := barrierJet (d:=d) (c:=c) hX
  refine And.elim (contradiction hd hdf hc hD hbounds.2 hl hK (u:=4*(c-d)*(1-2*x))) ?_
  apply (jD.mul jr).minMax (jD.mul jb)
  have htX : ∀ᶠ t in 𝓝 (0 : ℝ), X t ∈ Icc (0 : ℝ) 1 :=
    (hX.diff 0).continuousAt.eventually (by rw [hX.val]; exact Icc_mem_nhds hx.1 hx.2)
  have htP : ∀ᶠ t in 𝓝 (0 : ℝ), P t ∈ Icc (0 : ℝ) 1 :=
    (hP.diff 0).continuousAt.eventually (by rw [hP.val]; exact Icc_mem_nhds hp.1 hp.2)
  filter_upwards [htX,htP] with t ht ht'
  have h := hm (X t) ht (P t) ht'
  unfold high at h
  rw [mul_max_of_nonneg _ _ (hd.le.trans (barrierBounds hdc ht).1)] at h
  exact h
end RankFive.Cross

end

section

namespace RankFive
open Cross Set

private theorem boundary {R B a b : ℝ → ℝ} (hR : CrossSide R a) (hB : CrossSide B b)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 1 < high R B a b 0 t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 1 < high R B a b 1 t) :
    ∀ y ∈ Icc (0 : ℝ) 1,
    1 < high R B a b 0 y ∧ 1 < high R B a b 1 y ∧
    1 < high R B a b y 0 ∧ 1 < high R B a b y 1 := by
  intro y hy
  refine ⟨hr y hy,hb y hy,?_,?_⟩
  · have h := hb 0 (by simp)
    simp only [high,load,sub_zero,sub_self, hR.zero,mul_zero,zero_mul,add_zero,lt_max_iff] at h ⊢
    right
    have h' := h.resolve_left (by linarith [hR.origin])
    linarith only [h', mul_nonneg (sub_nonneg.mpr hy.2) (hB.nonneg 1 (by simp))]
  · have h := hr 1 (by simp)
    simp only [high,load,sub_zero,sub_self,hB.zero,mul_zero,zero_mul,add_zero,lt_max_iff] at h ⊢
    left
    have h' := h.resolve_right (by linarith [hB.origin])
    linarith only [h', mul_nonneg hy.1 (hR.nonneg 1 (by simp))]

private theorem floorHigh {R B a b : ℝ → ℝ} {τ : ℝ}
    (hR : CrossSide R a) (hB : CrossSide B b) (ht : τ ≤ 15/100)
    (hbudget : ∀ t ∈ Ioo (0 : ℝ) 1, a t / t + b (1-t) / (1-t) ≤ 32*τ)
    (he : ∀ y ∈ Icc (0 : ℝ) 1,
    1 < high R B a b 0 y ∧ 1 < high R B a b 1 y ∧
    1 < high R B a b y 0 ∧ 1 < high R B a b y 1) :
    ∀ y ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, 2/5 < high R B a b y p := by
  intro y hy p hp
  by_contra! h
  obtain ⟨hy0,hy1,-⟩ := he p hp
  obtain ⟨-,-,hp0,hp1⟩ := he y hy
  have hy' : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨hy.1.lt_of_ne (by intro e; subst y; linarith),hy.2.lt_of_ne (by intro e; subst y; linarith)⟩
  have hp' : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨hp.1.lt_of_ne (by intro e; subst p; linarith),hp.2.lt_of_ne (by intro e; subst p; linarith)⟩
  have ha := mul_nonneg hy.1 (hR.nonneg p hp)
  have hb := mul_nonneg (sub_nonneg.mpr hy.2) (hB.nonneg (1-p) (Ioo_subset_Icc_self (complement hp')))
  simp only [high,load,max_le_iff,lt_max_iff] at h hy0 hy1
  refine floorAux (a:=a p) (b:=b (1-p)) hy' hp' ?_ ?_ ?_
  · rcases hy1 with h'|h' <;> linarith [h.1,h.2]
  · rcases hy0 with h'|h' <;> linarith [h.1,h.2]
  · linarith only [hbudget p hp', ht]

/-- Rounding the exceptional vertex by a quadratic barrier and matched paths. -/
theorem crossing {R B a b : ℝ → ℝ} {τ l x p : ℝ}
    (hR : CrossSide R a) (hB : CrossSide B b)
    (hτ : τ ∈ Set.Icc (0 : ℝ) (15/100)) (hl : l ∈ Set.Icc (0 : ℝ) (1/10))
    (he : l * (1-l)^2 = 18/5 * τ^2)
    (hbudget : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a t / t + b (1-t) / (1-t) ≤ 32*τ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : R p + x * a p ≤ 1-l) (hb : B (1-p) + (1-x) * b (1-p) ≤ 1-l) :
    ∃ y ∈ ({0,1} : Set ℝ), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      R t + y * a t ≤ 1 ∧ B (1-t) + (1-y) * b (1-t) ≤ 1 := by
  by_contra h
  have hend : ∀ y ∈ ({0,1} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1, 1 < high R B a b y t := by
    intro y hy t ht
    exact lt_of_not_ge fun hle => h ⟨y,hy,t,ht,max_le_iff.mp hle⟩
  have hbd := boundary hR hB (hend 0 (by simp)) (hend 1 (by simp))
  have hfloor := floorHigh hR hB hτ.2 hbudget hbd
  have hcont : Continuous (Function.uncurry (high R B a b)) := by
    have hr₁ := hR.diffR.continuous
    have hr₂ := hR.diffa.continuous
    have hb₁ := hB.diffR.continuous
    have hb₂ := hB.diffa.continuous
    unfold Function.uncurry high load
    fun_prop
  obtain ⟨d,c,u,v,hd,hdl,hc,hu,hv,hdf,hm⟩ :=
    contact _ hcont hl.1 hx hp (max_le hr hb) hfloor hbd
  exact impossibleAt hR hB hu hv (by linarith : 0 < d) (by linarith [hl.1]) hc
    (cubic hd hdl he hτ) hdf (hbudget v hv) hm
end RankFive

end
