module

public import Joined.Location.DeletionShifted
public import Joined.Location.EndTestConstruction
public import Joined.Location.LocationEndChoice

@[expose] public section

namespace Window.Location

open Filter Finset

theorem location_slice_sizes {s : Sequence} (hs : s.Base) (i : ℕ) :
    let a := s.params i
    a.d ≤ a.n ∧ a.n ≤ a.r*a.d := by
  intro a
  have hValid := (hs.1 i).1
  have hNonneg := (hs.1 i).2.2.1
  exact ⟨(Nat.le_add_left _ _).trans hValid.2.2,
    by unfold Parameters.u at hNonneg; exact_mod_cast sub_nonneg.mp hNonneg⟩

/-- The original, capped and averaged tests of §19.4 on their actual
homogeneous spaces. -/
noncomputable def locationF0 (s : Sequence) (ε : ℝ) (i : ℕ) :
    Test ((s.params i).r*(s.params i).d) :=
  cellAverageTest (cellIndex (locationCellWidth (s.params i) ε))
    (deletionTest (s.params i).d (familyTest (s.family i)))

noncomputable def locationG0 (s : Sequence) (hs : s.Base) (ε : ℝ) (i : ℕ) :
    Test ((s.params i).r*(s.params i).d) :=
  cellAverageTest (cellIndex (locationCellWidth (s.params i) ε))
    (cappedTest (location_slice_sizes hs i).1 (locationEndSteps (s.params i) ε)
      (familyTest (s.family i)))

theorem location_end_tests_valid {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let F := locationF0 s ε i
      let G := locationG0 s hs ε i
      ShiftedTest (d := a.d) F ∧ ShiftedTest (d := a.d) G ∧
      (∀ X ∈ slice L a.d, F X ≤ G X) ∧
      (∀ rows : Fin a.r → Row L,
        (∀ j, rows j ∈ slice L a.d ∧ 0 < G (rows j)) →
          ε*(a.r:ℝ) ≤ ((univ \ univ.biUnion rows).card:ℝ)) ∧
      expectation (slice L a.d) F = expectation (slice a.n a.d) (familyTest (s.family i)) := by
  filter_upwards [location_end_cells_geometry hs hCase ε hε hε₁] with i hi
  let a := s.params i
  let L := a.r*a.d
  let h := locationEndSteps a ε
  let q := locationCellWidth a ε
  let f := familyTest (s.family i)
  have hd : a.d ≤ a.n := (location_slice_sizes hs i).1
  have hn : a.n ≤ L := (location_slice_sizes hs i).2
  have hf' : ShiftedTest (d := a.d) f := hf.1 i
  obtain ⟨hq,_,hqL,hslack,hPay,_⟩ := hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact cell_average_test_shifted _ (cell_index_monotone _) _
      (deletion_test_shifted hd hn f hf')
  · exact cell_average_test_shifted _ (cell_index_monotone _) _ (capped_test_shifted hd h f hf')
  · exact averaged_deletion_le_capped hd hn h q f hf'
  · intro rows hrows
    have hComp := averaged_capped_support hq hqL a hn (s.family i) (hs.1 i).2.2.2.2.1
      (hs.1 i).2.2.2.2.2.1 h hd hslack rows
      (fun j => mem_slice.mp (hrows j).1) (fun j => (hrows j).2)
    exact hPay.trans (by exact_mod_cast hComp)
  · change expectation (slice L a.d) (cellAverageTest (cellIndex q) (deletionTest a.d f)) =
      expectation (slice a.n a.d) f
    rw [cell_average_mean,deletion_test_mean hd hn]

end Window.Location
