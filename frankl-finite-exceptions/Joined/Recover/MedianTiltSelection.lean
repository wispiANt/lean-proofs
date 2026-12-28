module

public import Joined.Recover.MedianWeightVolume
public import Joined.Recover.PricedLocalGrid
public import Joined.Recover.TiltSelection

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1700000 in
/-- Round the grid median down to a pure width and remove the remaining
large positive ranks. The retained rows satisfy the tilted threshold. -/
theorem median_tilt_selection {a : Parameters} {D S F : Family a.n} {J R : ℕ}
    {ρ H s ε η₀ η₁ : ℝ}
    (ha : a.Valid) (hr : 0 < a.r) (hv : 0 < a.ϑ) (hv' : a.ϑ ≤ 1)
    (hn : a.n ≤ a.r*a.d)
    (hH : 1 ≤ H) (hR : (R : ℝ) ≤ 18*H*(a.r : ℝ)/a.ϑ^2)
    (hR₀ : R ≤ width a J) (hLow : a.t+R ≤ width a J) (hHigh : width a J+R < a.n)
    (hCenter : |(width a J : ℝ)-a.w| ≤ 2*ρ*a.w)
    (hScale : (R : ℝ)+a.r ≤ ρ*a.w)
    (hLoc : LocalizedAt a D S J H) (hFS : F ⊆ S)
    (hLoss : ((D \ F).card : ℝ) ≤ η₀*D.card)
    (G : Finset ℕ) (p : G → ℝ) (hPrice : PricedGrid a F J R ε G p)
    (hTail : ∀ K, InLocalWindow a ρ K →
      (((slice a.n a.d).filter (fun X => nearbyClass a (40*H) K X ∧
        s/a.ϑ ≤ centeredAtWidth a X (width a K))).card : ℝ) ≤ η₁*D.card)
    (hSlice : D ⊆ slice a.n a.d) :
    ∃ K, InLocalWindow a ρ K ∧ width a K < a.n ∧
      Nonempty (TiltSelection a D K H s ε (η₀+η₁)) := by
  classical
  let m₀ := width a J
  let lo := m₀-R
  let hi := m₀+R
  have hGrid (j : ℕ) (hj : j ∈ G) : lo ≤ j ∧ j ≤ hi := by
    obtain ⟨hL,hR⟩ := abs_le.mp (hPrice.support j hj)
    have hL' : (m₀ : ℝ) ≤ j+R := by linarith only [hL]
    have hR' : (j : ℝ) ≤ m₀+R := by linarith only [hR]
    have hL'' : m₀ ≤ j+R := by exact_mod_cast hL'
    have hR'' : j ≤ m₀+R := by exact_mod_cast hR'
    exact ⟨by dsimp [lo]; omega,hR''⟩
  have hGn (j : ℕ) (hj : j ∈ G) : j ≤ a.n :=
    ((hGrid j hj).2.trans hHigh.le)
  obtain ⟨m,hm,hMedL,hMedR⟩ := finite_prefix_median G p hPrice.nonneg hPrice.total
  have hmt : a.t ≤ m := by
    have h := (hGrid m hm).1
    dsimp [lo] at h
    change a.t+R ≤ m₀ at hLow
    omega
  have hmn : m < a.n := (hGrid m hm).2.trans_lt hHigh
  obtain ⟨K,hK,hKm,hmK,hKn,hMove⟩ :=
    median_pure_width_local hr hmt hmn hn hCenter (hPrice.support m hm) hScale
  let M := width a K
  let φ (x : Fin M) := leftPrefixWeight G p x.val
  let ψ (x : Fin (a.n-M)) := rightPrefixWeight G p (M+x.val)
  let Y := prefixTiltNoise a G p M
  have hrp : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hl : lo ≤ M+a.r := (hGrid m hm).1.trans hmK.le
  have hhi : M ≤ hi := hKm.trans (hGrid m hm).2
  have hTotal := prefix_weight_volume hKn.le hhi hl G hGrid p hPrice.nonneg hPrice.total
  have hVolume : (hi-lo+a.r : ℕ) ≤ 40*H*(a.r : ℝ)/a.ϑ^2 := by
    have h : hi-lo+a.r=2*R+a.r := by dsimp [hi,lo]; change R ≤ m₀ at hR₀; omega
    rw [h]
    push_cast
    have hv₂ : a.ϑ^2 ≤ 1 := by nlinarith only [mul_le_mul hv' hv' hv.le zero_le_one]
    have hr₂ := mul_le_mul_of_nonneg_left hv₂ hrp.le
    have hR₂ := (le_div_iff₀ (sq_pos_of_pos hv)).mp hR
    have hh : (a.r : ℝ) ≤ 4*H*(a.r : ℝ) := by
      have hp := mul_le_mul_of_nonneg_right hH hrp.le
      linarith only [hp,hrp]
    rw [le_div_iff₀ (sq_pos_of_pos hv)]
    nlinarith only [hR₂,hr₂,hh]
  have hMed := prefix_median_weights G p hPrice.nonneg hMedL hMedR
  have hL (x : Fin M) : 0 ≤ φ x ∧ φ x ≤ 1/2 :=
    ⟨(prefix_weight_unit G p hPrice.nonneg hPrice.total x.val).1.1,
      hMed.1 x.val (x.isLt.trans_le hKm)⟩
  have hR' (x : Fin (a.n-M)) : 0 ≤ ψ x ∧ ψ x ≤ 1 :=
    (prefix_weight_unit G p hPrice.nonneg hPrice.total (M+x.val)).2
  have hBad := median_right_exception_count a G p hPrice.nonneg hKn.le hmK hMedR
  have hMove' : |(J : ℝ)-K| ≤ 19*H/a.ϑ^2 := by
    have he : |(width a K : ℝ)-width a J|=(a.r : ℝ)*|(J : ℝ)-K| := by
      rw [width,width]
      push_cast
      rw [show (a.t : ℝ)+a.r*K-(a.t+a.r*J)=a.r*((K : ℝ)-J) by ring,
        abs_mul,abs_of_pos hrp,abs_sub_comm]
    rw [he] at hMove
    apply le_of_mul_le_mul_left _ hrp
    have hθ2 : a.ϑ^2 ≤ 1 := by nlinarith only [mul_le_mul hv' hv' hv.le zero_le_one]
    have hθR := mul_le_mul_of_nonneg_left hθ2 hrp.le
    have hHR := mul_le_mul_of_nonneg_right hH hrp.le
    have hrr := mul_le_mul_of_nonneg_right (hMove.trans (add_le_add_left hR (a.r : ℝ))) (sq_nonneg a.ϑ)
    have hv₂ := sq_pos_of_pos hv
    apply le_of_mul_le_mul_right _ hv₂
    have hh : (18*H*(a.r : ℝ)/a.ϑ^2+a.r)*a.ϑ^2=18*H*a.r+a.r*a.ϑ^2 := by
      field_simp [hv.ne'] <;> ring
    have he : (a.r : ℝ)*(19*H/a.ϑ^2)*a.ϑ^2=19*H*a.r := by field_simp [hv.ne'] <;> ring
    rw [hh] at hrr
    rw [he]
    nlinarith only [hrr,hθR,hHR]
  have hNearby (X : Row a.n) (hX : X ∈ F) : nearbyClass a (40*H) K X := by
    have hh := nearbyClass_recenter (hLoc.nearby X (hFS hX)) hMove'
    obtain ⟨j,hj,he,hz⟩ := hh
    refine ⟨j,hj,he.trans ?_,hz⟩
    exact div_le_div_of_nonneg_right (by linarith only [hH]) (sq_nonneg a.ϑ)
  let High := F.filter (fun X => s/a.ϑ < centeredAtWidth a X M)
  let F' := F \ High
  have hHigh' : (High.card : ℝ) ≤ η₁*D.card := by
    have hsub : High ⊆ (slice a.n a.d).filter (fun X => nearbyClass a (40*H) K X ∧
        s/a.ϑ ≤ centeredAtWidth a X (width a K)) := by
      intro X hx
      obtain ⟨hXF,hP⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hSlice (hLoc.subset (hFS hXF)),hNearby X hXF,hP.le⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hTail _ hK)
  have hDiff : ((D \ F').card : ℝ) ≤ (η₀+η₁)*D.card := by
    have hsub : D \ F' ⊆ (D \ F) ∪ High := by
      intro X hX
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hX
      by_cases hXF : X ∈ F
      · exact mem_union_right _ (by by_contra hp; exact hn (mem_sdiff.mpr ⟨hXF,hp⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hXF⟩)
    have h : ((D \ F').card : ℝ) ≤ ((D \ F).card : ℝ)+(High.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact h.trans ((add_le_add hLoss hHigh').trans_eq (by ring))
  refine ⟨K,hK,hKn,⟨⟨F',sdiff_subset.trans (hFS.trans hLoc.subset),hDiff,φ,ψ,hL,hR',hBad,
    hTotal.trans hVolume,Y,?_,?_,?_⟩⟩⟩
  · exact fun hm A B => prefix_tilt_noise_split hm G p hGn hPrice.total A B
  · intro X hX
    obtain ⟨hF,hN⟩ := mem_sdiff.mp hX
    exact le_of_not_gt (fun h => hN (mem_filter.mpr ⟨hF,h⟩))
  · intro X hX
    have h := hPrice.threshold X (sdiff_subset hX)
    unfold Y prefixTiltNoise
    linarith only [h]

end Window.Recover
