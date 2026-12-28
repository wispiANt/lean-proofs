module

public import Chord.RatioJEndpoint
public import Chord.RatioAntitoneInfinity

@[expose] public section

/-! An antitone density ratio yields a nondecreasing integral ratio as
the variance weight shifts toward the origin. -/

open MeasureTheory Set

namespace Chord

theorem integral_weighted_nonneg_of_upper_negative {d : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (q : ℝ → ℝ)
    (hupper : ∀ ⦃s t⦄, 0 < s → s ≤ t → q s < 0 → q t < 0)
    (hA : IntegrableOn (fun t => ratioWeight d a t*q t) (Ioi 0))
    (hB : IntegrableOn (fun t => ratioWeight d b t*q t) (Ioi 0))
    (hz : 0 ≤ ∫ t in Ioi 0, ratioWeight d a t*q t) :
    0 ≤ ∫ t in Ioi 0, ratioWeight d b t*q t := by
  let U := {t : ℝ | 0 < t ∧ q t < 0}
  by_cases hU : U.Nonempty
  · let l := sInf U
    have hbelow : BddBelow U := ⟨0,fun _ h => h.1.le⟩
    have hl : 0 ≤ l := le_csInf hU fun _ h => h.1.le
    have hsign (t : ℝ) (ht : 0 < t) : (t-l)*q t ≤ 0 := by
      rcases lt_trichotomy t l with h | rfl | h
      · have hq : 0 ≤ q t := le_of_not_gt
          (fun htq => h.not_ge (csInf_le hbelow (show t ∈ U from ⟨ht,htq⟩)))
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hq
      · simp
      · obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hU h
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (hupper hs.1 hst.le hs.2).le
    have hpos (r : ℝ) (hr : 0 ≤ r) : 0 < ratioWeight d r l := by
      unfold ratioWeight
      positivity
    exact (mul_nonneg (div_nonneg (hpos b (ha.trans hab.le)).le (hpos a ha).le) hz).trans
      (weighted_integrals_one_crossing d ha hab hl volume q hsign hA hB)
  · apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have hq : 0 ≤ q t := le_of_not_gt (fun h => hU ⟨t,ht,h⟩)
    have hb := ha.trans hab.le
    have ht' : 0 ≤ t := ht.le
    exact mul_nonneg (by unfold ratioWeight; positivity) hq

theorem halfJ_eq_weighted_density {a : ℝ} (ha : 0 < a) (d : ℕ) (q v : ℝ) :
    halfJ d a q v = v*(∫ t in Ioi (0 : ℝ), ratioWeight d v t*kernelDensity ha q t) := by
  rw [halfJ_change ha]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [ratioWeight,one_mul,div_eq_mul_inv,mul_comm]

theorem J_ratio_mono_of_density_ratio_antitone {d : ℕ} {m δ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m)
    (hR : AntitoneOn (fun t => kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t)
      (Ioi 0)) :
    MonotoneOn (fun v => halfJ d (1-m) (1-δ) v/halfJ d m δ v) (Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  let P (v : ℝ) := halfJ d (1-m) (1-δ) v
  let N (v : ℝ) := halfJ d m δ v
  let z := P a/N a
  let F (t : ℝ) := kernelDensity (sub_pos.mpr hm₁) (1-δ) t
  let H (t : ℝ) := kernelDensity hm₀ δ t
  let q (t : ℝ) := F t-z*H t
  have hN (v : ℝ) (hv : 0 < v) : 0 < N v := halfJ_pos hm₀.le hv hn
  have hIF (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*F t) (Ioi 0) :=
    kernelDensity_weight_integrable (sub_pos.mpr hm₁) hv hp
  have hIH (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*H t) (Ioi 0) :=
    kernelDensity_weight_integrable hm₀ hv hn
  have hQ (v t : ℝ) : ratioWeight d v t*q t = ratioWeight d v t*F t-z*(ratioWeight d v t*H t) := by
    dsimp [q]
    ring
  have hI (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*q t) (Ioi 0) := by
    simp_rw [hQ]
    exact (hIF v hv).sub ((hIH v hv).const_mul z)
  have he (v : ℝ) (hv : 0 < v) :
      v*(∫ t in Ioi 0, ratioWeight d v t*q t) = P v-z*N v := by
    simp_rw [hQ]
    rw [integral_sub (hIF v hv) ((hIH v hv).const_mul z),integral_const_mul]
    change _ = halfJ d (1-m) (1-δ) v-z*halfJ d m δ v
    rw [halfJ_eq_weighted_density (sub_pos.mpr hm₁),halfJ_eq_weighted_density hm₀]
    change v*((∫ t in Ioi 0, ratioWeight d v t*F t)-z*(∫ t in Ioi 0, ratioWeight d v t*H t)) =
      v*(∫ t in Ioi 0, ratioWeight d v t*F t)-z*(v*(∫ t in Ioi 0, ratioWeight d v t*H t))
    ring
  have hzero : (∫ t in Ioi 0, ratioWeight d a t*q t) = 0 := by
    have h := he a ha
    rw [div_mul_cancel₀ (P a) (hN a ha).ne',sub_self,mul_eq_zero] at h
    exact h.resolve_left (show 0 < a from ha).ne'
  have hsign {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hq : q s < 0) : q t < 0 := by
    have ht := hs.trans_le hst
    have Hs : 0 < H s := kernelDensity_pos hm₀ δ hs
    have Ht : 0 < H t := kernelDensity_pos hm₀ δ ht
    have hs' : F s/H s < z := (div_lt_iff₀ Hs).mpr (sub_neg.mp hq)
    have ht' : F t/H t < z := (hR hs ht hst).trans_lt hs'
    exact sub_neg.mpr ((div_lt_iff₀ Ht).mp ht')
  have h := integral_weighted_nonneg_of_upper_negative (show 0 < a from ha).le hab q
    (fun {_ _} => hsign) (hI a ha) (hI b hb) hzero.ge
  have H := mul_nonneg (show 0 < b from hb).le h
  rw [he b hb] at H
  exact (le_div_iff₀ (hN b hb)).mpr (sub_nonneg.mp H)

end Chord
