module

public import Joined.Recover.WidthSlowChoice

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

/-- A maximizing atom lies in the smaller of the two local windows. -/
theorem eventually_local_peak (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρ : LocalWidthScale s ρ) :
    ∀ᶠ i in atTop, ∃ J ∈ feasibleWidths (s.params i),
      pureAtom (s.params i) J = peakAtom (s.params i) ∧
      |(width (s.params i) J : ℝ)-(s.params i).w| ≤ 2*ρ i*(s.params i).w := by
  classical
  filter_upwards [hρ.2.2 (1/2) (by norm_num)] with i hi
  let a := s.params i
  let atoms := insert 0 ((feasibleWidths a).image (pureAtom a))
  have hP : 0 < peakAtom a := peak_atom_positive a (hb.1 i).1
  have hm : peakAtom a ∈ atoms := max'_mem _ _
  have hi' : peakAtom a ∈ (feasibleWidths a).image (pureAtom a) := by
    rcases mem_insert.mp hm with hh | hh
    · exact False.elim (hP.ne' hh)
    · exact hh
  obtain ⟨J,hJ,he⟩ := mem_image.mp hi'
  refine ⟨J,hJ,he,?_⟩
  by_contra! hbad
  have hh : (J ∈ (feasibleWidths a).filter fun j =>
    ((2 : ℕ) : ℝ)*ρ i*a.w < |(width a j : ℝ)-a.w|) := by
    apply mem_filter.mpr
    exact ⟨hJ,by simpa only [Nat.cast_ofNat] using hbad⟩
  have hsum : pureAtom a J ≤ distantAtomMass a (ρ i) :=
    single_le_sum (fun j _ => pure_atom_zero_or_pos a j) hh
  have hhi : |distantAtomMass a (ρ i)| ≤ 1/2*|peakAtom a| := hi
  rw [abs_of_pos hP] at hhi
  linarith only [he,hsum,(le_abs_self _).trans hhi,hP]

end Window.Recover
