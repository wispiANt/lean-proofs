module

public import Joined.Location.LocationSubpower
public import Joined.Location.RankTailScale

@[expose] public section

namespace Window.Location

open Filter Finset LastTools Asymptotics
open scoped Topology

def auxiliaryParameters (a : Parameters) (h : ℕ) : Parameters :=
  ⟨a.r, a.t-h, a.r*a.d, a.d⟩

theorem auxiliary_width_eq (a : Parameters) (K h : ℕ) (hh : h ≤ a.t) :
    width (auxiliaryParameters a h) K = width a K-h := by
  change (a.t-h)+a.r*K = a.t+a.r*K-h
  omega

theorem auxiliary_rate (a : Parameters) (h : ℕ) (hd : 0 < a.d) :
    (auxiliaryParameters a h).p = 1/(a.r:ℝ) := by
  unfold auxiliaryParameters Parameters.p
  push_cast
  have hd' : (a.d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hr : (a.r:ℝ) = 0
  · simp [hr]
  · field_simp

theorem auxiliary_prefix_mean (a : Parameters) (K h : ℕ) (hr : 0 < a.r) (hd : 0 < a.d) :
    (auxiliaryParameters a h).p * width (auxiliaryParameters a h) K =
      K + ((a.t-h:ℕ):ℝ)/a.r := by
  rw [auxiliary_rate a h hd]
  have hr' : (a.r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold width auxiliaryParameters
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
/-- Both rank laws in (20.2) have extremely small mass off the
coordinate band, with the same reference P. -/
theorem location_rank_tail_bounds {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hH : ∀ᶠ i in atTop, h i ≤ (s.params i).t) :
    ∀ᶠ i in atTop, let a := s.params i
      let a' := auxiliaryParameters a (h i)
      let P := (Split.pure a (K i)).P
      let w := P*Real.log P
      let E := 2*Real.exp (-(1/32:ℝ)*(Real.log P)^2)
      sprob (univ : Row a.n) a.d
        (fun X => w < |(prefixCount (width a (K i)) X:ℝ)-K i|) ≤ E ∧
      sprob (univ : Row a'.n) a'.d
        (fun X => w < |(prefixCount (width a' (K i)) X:ℝ)-K i|) ≤ E := by
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  have hPt : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hLog := Real.tendsto_log_atTop.comp hPt
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  filter_upwards [location_prefix_mean hs hCase hLoc,hH,hPt.eventually_ge_atTop 6,
    hLog.eventually_ge_atTop 1,hLam.eventually_lt_const (show (0:ℝ) < 1/6 by norm_num)]
    with i hi hh hp hlog hlam
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  have hV : a.Valid := (hs.1 i).1
  have hr : 0 < a.r := lt_of_lt_of_le (by decide : 0 < 3) hV.1
  have hT : 1 ≤ a.t := hV.2.1
  have htd : a.t+a.d ≤ a.n := hV.2.2
  have hn : 0 < a.n := by omega
  have hdn : a.d ≤ a.n := by omega
  have hna : a.n ≤ a'.n := by
    have hu : 0 ≤ a.u := (hs.1 i).2.2.1
    unfold Parameters.u at hu
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hu
  have hd : 0 < a.d := by
    by_contra! hz
    have hz' : a.d = 0 := Nat.eq_zero_of_le_zero hz
    simp [a',auxiliaryParameters,hz'] at hna
    omega
  have hP : 0 < P i := (by norm_num : (0:ℝ) < 6).trans_le hp
  have hP₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (by positivity)
  have hpK : 0 < K i := by
    have : (0:ℝ) < K i := by rw [← hP₂]; positivity
    exact_mod_cast this
  have hm : 0 < width a (K i) := by unfold width; omega
  have hm' : 0 < width a' (K i) := by simp only [a',auxiliaryParameters,width]; positivity
  have hmN : width a (K i) < a.n := by
    have hNr : (0:ℝ) < a.n := by exact_mod_cast hn
    have hMR : (width a (K i):ℝ) < a.n := by
      have h := hi.1
      change (width a (K i):ℝ) ≤ 3*a.n/4 at h
      linarith only [h,hNr]
    exact_mod_cast hMR
  have hmN' : width a' (K i) < a'.n := by
    change width (auxiliaryParameters a (h i)) (K i) < a'.n
    rw [auxiliary_width_eq a (K i) _ hh]
    exact (Nat.sub_le _ _).trans_lt (hmN.trans_le hna)
  have hmean₀ : (K i:ℝ) ≤ a.p*width a (K i) := hi.2.1
  have hmean₁ : a.p*width a (K i)-(K i:ℝ) ≤ 3*a.lam := by
    have hh := hi.2.2
    change a.p*width a (K i)-_ ≤ _ at hh
    linarith
  have hAux := auxiliary_prefix_mean a (K i) (h i) hr hd
  have hAux₀ : 0 ≤ ((a.t-h i:ℕ):ℝ)/a.r := by positivity
  have hAux₁ : ((a.t-h i:ℕ):ℝ)/a.r ≤ a.lam := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le a.t (h i)) (by positivity)
  have hLam₀ : 0 ≤ a.lam := by unfold Parameters.lam; positivity
  have hlam' : a.lam/P i < 1/6 := hlam
  have hsmall : 3*a.lam ≤ P i/2 := by linarith only [(div_lt_iff₀ hP).mp hlam']
  have hlog' : 1 ≤ Real.log (P i) := hlog
  have hhalf : P i/2 ≤ P i*Real.log (P i)/2 := by nlinarith only [mul_le_mul_of_nonneg_left hlog' hP.le]
  have hPLe : P i/2 ≤ (P i)^2 := by nlinarith only [mul_nonneg hP.le (show 0 ≤ P i-1/2 by linarith)]
  have ha' : a'.d = a.d := rfl
  have hconst : min (1/(16*(2:ℝ))) (1/8) = 1/32 := by norm_num
  change sprob (univ : Row a.n) a.d
      (fun X => P i*Real.log (P i) < |(prefixCount (width a (K i)) X:ℝ)-K i|) ≤
        2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2) ∧
    sprob (univ : Row a'.n) a'.d
      (fun X => P i*Real.log (P i) < |(prefixCount (width a' (K i)) X:ℝ)-K i|) ≤
        2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)
  constructor
  · have h := prefix_rank_log_tail hd hdn hm hmN (P i) 2 (by linarith) (by norm_num)
      (by have he : (a.d:ℝ)*width a (K i)/a.n = a.p*width a (K i) := by unfold Parameters.p; ring
          rw [he]; linarith only [hmean₁,hsmall,hPLe,hP₂])
      (by have he : (a.d:ℝ)*width a (K i)/a.n = a.p*width a (K i) := by unfold Parameters.p; ring
          rw [he,abs_of_nonneg (sub_nonneg.mpr hmean₀)]
          exact hmean₁.trans (hsmall.trans hhalf))
    rwa [hconst] at h
  · have hne : a'.d ≤ a'.n := ha'.trans_le (hdn.trans hna)
    have he : (a'.d:ℝ)*width a' (K i)/a'.n = a'.p*width a' (K i) := by unfold Parameters.p; ring
    have h := prefix_rank_log_tail (show 0 < a'.d from hd) hne hm' hmN' (P i) 2
      (by linarith) (by norm_num) (by rw [he,hAux]; linarith only [hAux₁,hsmall,hPLe,hP₂,hLam₀])
      (by rw [he,hAux]; rw [show (K i:ℝ)+((a.t-h i:ℕ):ℝ)/a.r-K i =
        ((a.t-h i:ℕ):ℝ)/a.r by ring,abs_of_nonneg hAux₀]
          linarith only [hAux₁,hsmall,hhalf,hLam₀])
    rwa [hconst] at h

end Window.Location
