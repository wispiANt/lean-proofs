module

public import FranklWangUniform.SevenBound
public import FranklWangUniform.Assembly

@[expose] public section

namespace FranklWangUniform
open Finset Local

theorem local_bound (p : EndpointParameters) {n} (Q : Finset (Fin n)) (F : Family n)
    (hq : Q.card = p.q) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) :
    localScore p Q F ≤ 2*p.l/(p.q : ℚ) := by
  by_cases h : p.l ≤ 2
  · exact small_score hq hm hi h
  obtain ⟨G,hg,hi',hm',hs,le,_⟩ := reshift_score p hf hi hm
  rw [full_score hq hf hm,full_score hq hg hm'] at le
  apply le.trans
  by_cases hd : 5 ≤ p.d
  · exact (large_local hq hg hi' hm' hs hd).1
  have := p.small (by omega)
  exact (seven_local (by omega) (by omega) hq hi' hs).1

theorem pointwiseSurplus : PointwiseSurplus := by
  intro p T x hx
  have h := local_bound p _ (T.legalComplements (T.tail \ x)) (T.active_card hx) (filter_subset _ _)
    (T.active_complements_intersect hx) (T.active_complements_increasing hx)
  rw [T.localScore_eq_two_sub_phi] at h
  have hq : (0 : ℚ) < p.q := by
    exact_mod_cast (show 0 < p.q from by unfold EndpointParameters.q; have := p.two_le_d; omega)
  have he : (p.q : ℚ) = p.d + p.l := by simp [EndpointParameters.q]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hq).mpr
  have hh := (le_div_iff₀ hq).mp h
  nlinarith only [he,hh]

/-- The bound `MainBound`, proved without the equality classification. -/
theorem mainBound : MainBound := bound_of_pointwise pointwiseSurplus

end FranklWangUniform
