module

public import Joined.Location.LocationFirstClipApplication

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The first-clip upper inequality (19.3), with the exact variance
normalization of H and a concrete little-o remainder. -/
theorem location_first_clip_upper {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) :
    let S := locationClipped hs ε v
    let B := firstClipBudget hs ε
    LittleO S.deficit B →
    ∃ error : ℕ → ℝ, LittleO error B ∧ ∀ᶠ i in atTop,
      √(2*Real.pi)*((expectation (slice (s.params i).n (s.params i).d)
        (familyTest (s.family i))-1/2)+locationGain hs ε i) ≤
          S.pairCubic i/2-S.cubic i/6+error i := by
  intro S B h
  refine ⟨S.deficit,h,?_⟩
  filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁] with i hi
  let A := locationHomogeneous s ε
  have hE : A.average i (A.test i) =
      expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i)) := hi.2.2.2.2
  have hG : locationGain hs ε i = S.average i (S.test i)-A.average i (A.test i) := rfl
  have hMu : S.mu i =
      ((expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i))-1/2)+
        locationGain hs ε i) := by
    rw [hG,← hE]
    unfold HomogeneousSequence.mu
    ring
  have hDef : √(2*Real.pi)*S.mu i-S.pairCubic i/2+S.cubic i/6 ≤ S.deficit i := by
    unfold HomogeneousSequence.deficit
    have h := le_max_right (0:ℝ)
      (√(2*Real.pi)*S.mu i-S.pairCubic i/2+S.cubic i/6)
    convert h using 2; norm_num
  rw [← hMu]
  linarith only [hDef]

end Window.Location
