module

public import Chord.PoissonJPositive
public import Chord.PoissonChordLevel
public import Chord.PoissonChordSpacing
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! The Poisson chord slope comparison from the two rounding
inequalities. -/

open Set Filter MeasureTheory
open scoped Topology

namespace Chord

theorem hasDerivAt_poisQuantile (k : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (poisQuantile k) (-(poissonSlope k (poisQuantile k p))⁻¹) p := by
  have hu := poisQuantile_spec k hp
  have hd : HasDerivAt (poisCDF k) (-(poissonSlope k (poisQuantile k p))) (poisQuantile k p) :=
    poisCDF_hasDerivAt k _
  have he : ∀ᶠ q in 𝓝 p, poisCDF k (poisQuantile k q) = q := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    exact (poisQuantile_spec k hq).2
  have h := hd.of_local_left_inverse (continuousAt_poisQuantile k hp)
    (neg_ne_zero.mpr (poissonSlope_pos k hu.1).ne') he
  simpa only [inv_neg] using h

theorem hasDerivAt_poissonChord (k : ℕ) (f : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (poissonChord k f)
      (-((1-f)/poissonSlope k (poisQuantile k p)+f/poissonSlope (k+1) (poisQuantile (k+1) p))) p := by
  have h := ((hasDerivAt_poisQuantile k hp).const_mul (1-f)).add
    ((hasDerivAt_poisQuantile (k+1) hp).const_mul f)
  change HasDerivAt ((fun y => (1-f)*poisQuantile k y)+(fun y => f*poisQuantile (k+1) y)) _ p
  simpa only [div_eq_mul_inv,mul_neg,← neg_add] using h

noncomputable def poissonRoundingUpper (k : ℕ) (p x : ℝ) : ℝ :=
  x*poissonSlope k x+(x-((k : ℝ)+1))*(p-poisCDF k x)

theorem hasDerivAt_poissonSlope (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (poissonSlope k) ((k/x-1)*poissonSlope k x) x := by
  have hh := ((((hasDerivAt_id x).neg.exp).mul ((hasDerivAt_id x).pow k)).div_const (k.factorial : ℝ))
  convert hh using 1
  · rfl
  · simp only [id_eq,Pi.neg_apply,Pi.pow_apply]
    unfold poissonSlope
    by_cases hk : k = 0
    · simp [hk]
    · have hxk : x^k = x^(k-1)*x := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      rw [hxk]
      field_simp [hx.ne']
      ring

theorem hasDerivAt_poissonRoundingUpper (k : ℕ) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (poissonRoundingUpper k p) (p-poisCDF k x) x := by
  have h₁ := (hasDerivAt_id x).mul (hasDerivAt_poissonSlope k hx)
  have hc : HasDerivAt (poisCDF k) (-(poissonSlope k x)) x := poisCDF_hasDerivAt k x
  have h₂ := ((hasDerivAt_id x).sub_const ((k : ℝ)+1)).mul (hc.const_sub p)
  convert h₁.add h₂ using 1
  · rfl
  · simp only [id_eq,neg_neg]
    field_simp [hx.ne']
    ring

private theorem poissonRoundingUpper_strictConvex (k : ℕ) (p : ℝ) :
    StrictConvexOn ℝ (Ioi 0) (poissonRoundingUpper k p) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_poissonRoundingUpper k p hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have he : deriv (poissonRoundingUpper k p) =ᶠ[𝓝 x] (fun y => p-poisCDF k y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hasDerivAt_poissonRoundingUpper k p hy).deriv
    have hc : HasDerivAt (poisCDF k) (-(poissonSlope k x)) x := poisCDF_hasDerivAt k x
    change 0 < deriv (deriv (poissonRoundingUpper k p)) x
    rw [Filter.EventuallyEq.deriv_eq he,(hc.const_sub p).deriv,neg_neg]
    exact poissonSlope_pos k hx

private theorem poisson_gap_ratio_ge_distance (k : ℕ) {u x : ℝ}
    (hu : 0 < u) (hku : (k : ℝ) ≤ u) (hux : u ≤ x) :
    x-u ≤ (poisCDF k u-poisCDF k x)/poissonSlope k x := by
  have hx := hu.trans_le hux
  let L := poissonSlope k
  have hL : AntitoneOn L (Icc u x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u x)
    · exact fun t ht => (hasDerivAt_poissonSlope k (hu.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      have ht₀ := hu.trans_le (interior_subset ht).1
      exact (hasDerivAt_poissonSlope k ht₀).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨hut,_⟩ := interior_subset ht
      have ht₀ := hu.trans_le hut
      change deriv (poissonSlope k) t ≤ 0
      rw [(hasDerivAt_poissonSlope k ht₀).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((div_le_one ht₀).mpr (hku.trans hut))) (poissonSlope_pos k ht₀).le
  have hcomp : (∫ t in u..x, L x) ≤ ∫ t in u..x, L t := by
    have hC : Continuous L := by unfold L poissonSlope; fun_prop
    exact intervalIntegral.integral_mono_on hux (continuous_const.intervalIntegrable _ _)
      (hC.intervalIntegrable _ _) (fun t ht => hL ht ⟨hux,le_rfl⟩ ht.2)
  have he : (∫ t in u..x, L t) = poisCDF k u-poisCDF k x := by
    have hC : Continuous L := by unfold L poissonSlope; fun_prop
    have hD (t : ℝ) : HasDerivAt (fun y => -poisCDF k y) (L t) t := by
      have hh : HasDerivAt (poisCDF k) (-(L t)) t := poisCDF_hasDerivAt k t
      change HasDerivAt (-poisCDF k) (L t) t
      simpa only [neg_neg] using hh.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hC.intervalIntegrable _ _)]
    ring
  rw [intervalIntegral.integral_const,smul_eq_mul,he] at hcomp
  exact (le_div_iff₀ (poissonSlope_pos k hx)).mpr hcomp

theorem poisson_chord_inverse_slope_lt (k : ℕ) {p u v x f L V : ℝ}
    (hf : f ∈ Ioo 0 1) (hu : 0 < u) (hku : (k : ℝ) ≤ u) (huv : u < v)
    (hux : u ≤ x) (huP : poisCDF k u = p) (hvP : poisCDF (k+1) v = p)
    (hL : 0 < L) (hV : 0 < V) (hb : (k : ℝ)+f < x)
    (hH : L*V ≤ poissonRoundingUpper k p x)
    (hcomp : poissonSlope k x*V+(x-((k : ℝ)+f))*(p-poisCDF k x) ≤ L*V)
    (hcap : V ≤ x-(1-f)*(p-poisCDF k x)/poissonSlope k x) :
    1/L < (1-f)/poissonSlope k u+f/poissonSlope (k+1) v := by
  let T := poissonRoundingUpper k p
  let a := poissonSlope k u
  let A := poissonSlope (k+1) v
  let h := (p-poisCDF k x)/poissonSlope k x
  have hx := hu.trans_le hux
  have ha : 0 < a := poissonSlope_pos k hu
  have hA : 0 < A := poissonSlope_pos (k+1) (hu.trans huv)
  have hHpos : 0 < T x := (mul_pos hL hV).trans_le hH
  have hg : x-u ≤ h := by simpa only [h,huP] using poisson_gap_ratio_ge_distance k hu hku hux
  have hTu : T u = u*a := by unfold T poissonRoundingUpper a; rw [huP,sub_self,mul_zero,add_zero]
  have hTv : T v = v*A := by
    have he := poisCDF_succ_eq_add_slope k v
    rw [hvP] at he
    have ha' : poissonSlope (k+1) v = v*poissonSlope k v/((k : ℝ)+1) := by
      unfold poissonSlope
      rw [Nat.factorial_succ,pow_succ]
      push_cast only [Nat.cast_mul,Nat.cast_succ]
      have h₁ : 0 < (k : ℝ)+1 := by positivity
      have h₂ : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      field_simp [h₁.ne',h₂.ne']
      <;> ring
    unfold T poissonRoundingUpper A
    rw [show p-poisCDF k v = poissonSlope (k+1) v by linarith only [he]]
    apply (mul_right_inj' (by positivity : ((k : ℝ)+1) ≠ 0)).mp
    rw [ha']
    field_simp
    <;> ring
  have hcurv := poissonRoundingUpper_strictConvex k p
  have tangent {s t D : ℝ} (hs : 0 < s) (ht : 0 < t)
      (he : s ≠ t) (hd : HasDerivAt T D s) :
      T s+D*(t-s) < T t := by
    rcases lt_or_gt_of_ne he with h | h
    · have hh := hcurv.lt_slope_of_hasDerivAt (mem_Ioi.mpr hs) (mem_Ioi.mpr ht) h hd
      rw [slope_def_field] at hh
      have hh' := (lt_div_iff₀ (sub_pos.mpr h)).mp hh
      linarith only [hh']
    · have hh := hcurv.slope_lt_of_hasDerivAt (mem_Ioi.mpr ht) (mem_Ioi.mpr hs) h hd
      rw [slope_def_field] at hh
      have hh' := (div_lt_iff₀ (sub_pos.mpr h)).mp hh
      linarith only [hh',show D*(s-t) = -(D*(t-s)) by ring]
  have hDU : HasDerivAt T 0 u := by
    have hd := hasDerivAt_poissonRoundingUpper k p hu
    rwa [huP,sub_self] at hd
  have htanU : u*a ≤ T x := by
    rcases hux.eq_or_lt with he | he
    · rw [← he,hTu]
    · have hh := tangent hu hx he.ne hDU
      rw [zero_mul,add_zero,hTu] at hh
      exact hh.le
  have htanV : x*A ≤ T x ∧ (x ≠ v → x*A < T x) := by
    have hD := hasDerivAt_poissonRoundingUpper k p (hu.trans huv)
    have hDe : p-poisCDF k v = A := by
      have he := poisCDF_succ_eq_add_slope k v
      rw [hvP] at he
      dsimp [A]; linarith only [he]
    rw [hDe] at hD
    by_cases he : x = v
    · exact ⟨he.symm ▸ hTv.ge,fun hh => (hh he).elim⟩
    · have hh := tangent (hu.trans huv) hx (Ne.symm he) hD
      rw [hTv] at hh
      have hstrict : x*A < T x := by nlinarith only [hh]
      exact ⟨hstrict.le,fun _ => hstrict⟩
  have h₁ : x ≤ T x/a+h := by
    have hh : u ≤ T x/a := (le_div_iff₀ ha).mpr htanU
    linarith only [hg,hh]
  have h₂ : x ≤ T x/A := (le_div_iff₀ hA).mpr htanV.1
  have hstrict : x < (1-f)*(T x/a+h)+f*(T x/A) := by
    by_cases he : x = v
    · have hxU : u < x := he ▸ huv
      have hTU : u*a < T x := by
        have hh := tangent hu hx hxU.ne hDU
        rwa [hTu,zero_mul,add_zero] at hh
      have hi : u < T x/a := (lt_div_iff₀ ha).mpr hTU
      have hi' : x < T x/a+h := by linarith only [hg,hi]
      nlinarith only [mul_lt_mul_of_pos_left hi' (sub_pos.mpr hf.2),mul_le_mul_of_nonneg_left h₂ hf.1.le]
    · have h₂' := (lt_div_iff₀ hA).mpr (htanV.2 he)
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hf.2.le),mul_lt_mul_of_pos_left h₂' hf.1]
  have hVF : V ≤ x-(1-f)*h := by simpa only [h,mul_div_assoc] using hcap
  have hHdef : T x = poissonSlope k x*(x-(1-f)*h)+(x-((k : ℝ)+f))*(p-poisCDF k x) := by
    unfold T poissonRoundingUpper h
    field_simp [(poissonSlope_pos k hx).ne']
    ring
  have hquot : 1/L ≤ (x-(1-f)*h)/T x := by
    apply (div_le_div_iff₀ hL hHpos).mpr
    rw [one_mul,hHdef]
    have he : 0 ≤ L-poissonSlope k x := by
      have hQ : 0 ≤ p-poisCDF k x := sub_nonneg.mpr (huP ▸ (poisCDF_strictAntiOn k).antitoneOn
        (mem_Ici.mpr hu.le) (mem_Ici.mpr hx.le) hux)
      apply nonneg_of_mul_nonneg_right _ hV
      linarith only [hcomp,mul_nonneg (sub_nonneg.mpr hb.le) hQ]
    have hg' := mul_le_mul_of_nonneg_left hVF he
    nlinarith only [hg',hcomp]
  apply hquot.trans_lt
  apply (div_lt_iff₀ hHpos).mpr
  linarith only [hstrict,show (1-f)*(T x/a+h)+f*(T x/A) =
      ((1-f)/a+f/A)*T x+(1-f)*h by ring]

end Chord
