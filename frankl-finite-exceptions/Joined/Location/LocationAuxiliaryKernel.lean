module

public import Joined.Location.AuxiliaryNormal
public import Joined.Location.LocationBandScale
public import Joined.Location.LocationSecondClipBudget
public import Joined.Location.PrecisionWholeKernel
public import Joined.Location.RankFeasibility

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

private theorem shift_cast_test {n l d : ℕ} (h : n = l) (f : Test n)
    (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (cast (congrArg Test h) f) := by subst l; exact hf

private theorem transport_auxiliary_rank_mean {l L m' m N' N k j : ℕ}
    (hl : l = m+N) (hL : m'+N' = L)
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hj : j ≤ N)
    (f : Test l) :
    expectation (naturalRank L (k+j) m' k)
      (cast (congrArg Test hL) (auxiliaryTest (N' := N') (cast (congrArg Test hl) f))) =
    expectation (naturalRank l (k+j) m k) f := by
  subst l L
  exact auxiliary_test_rank_mean hm hN hk hj f

private theorem transport_auxiliary_capped {l L m' m N' N d : ℕ}
    (hl : l = m+N) (hL : m'+N' = L)
    (hm : m' ≤ m) (hN : N ≤ N') (hd : d ≤ l) (f : Test l) (hf : ShiftedTest (d := d) f)
    (X : Row L) (hX : X ∈ slice L d) :
    cast (congrArg Test hL) (auxiliaryTest (N' := N') (cast (congrArg Test hl) f)) X ≤
      cappedTest hd (m-m') f X := by
  subst l L
  rw [cappedTest,dite_eq_left (mem_slice.mp hX)]
  exact auxiliary_test_dominated hm hN hd f hf X (mem_slice.mp hX)

private theorem transport_auxiliary_nonneg {l L m' m N' N d : ℕ}
    (hl : l = m+N) (hL : m'+N' = L)
    (f : Test l) (hf : ShiftedTest (d := d) f) (X : Row L) (hX : X ∈ slice L d) :
    0 ≤ cast (congrArg Test hL) (auxiliaryTest (m' := m') (N' := N')
      (cast (congrArg Test hl) f)) X := by
  subst l L
  exact auxiliary_test_nonneg f (fun X hX => (hf.1 X hX).1) X (mem_slice.mp hX)

/-- The actual auxiliary test, using the two placement kernels on
the prescribed split of the homogeneous slice. -/
noncomputable def locationAuxiliaryTest (s : Sequence) (ε : ℝ) (K j : ℕ) :
    Test ((s.params j).r*(s.params j).d) :=
  let a := s.params j
  let h := locationEndSteps a ε
  let b := Split.pure a K
  let b' := Split.pure (auxiliaryParameters a h) K
  if hm : b.m ≤ a.n then
    if hm' : b'.m ≤ (auxiliaryParameters a h).n then
      let hh : a.n = b.m+b.N := (Nat.add_sub_of_le hm).symm
      let hL : b'.m+b'.N = a.r*a.d := Nat.add_sub_of_le hm'
      cast (congrArg Test hL) (auxiliaryTest (m' := b'.m) (N' := b'.N)
        (cast (congrArg Test hh) (familyTest (s.family j))))
    else fun _ => 0
  else fun _ => 0

/-- The auxiliary test is bounded between zero and the uncensored
capped test and has exactly the prescribed central rank means. -/
theorem location_auxiliary_kernel_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ j in atTop, let a := s.params j
      let h := locationEndSteps a ε
      let b := Split.pure a (K j)
      let b' := Split.pure (auxiliaryParameters a h) (K j)
      let f := familyTest (s.family j)
      let g := locationAuxiliaryTest s ε (K j) j
      let hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 j).1.2.2
      (∀ X ∈ slice (auxiliaryParameters a h).n a.d, 0 ≤ g X ∧ g X ≤ cappedTest hd h f X) ∧
      (∀ X ∈ slice (auxiliaryParameters a h).n a.d, g X ∈ Set.Icc 0 1) ∧
      (∀ J : ℤ, |J| ≤ locationBandRadius (K j) → rankTestMean b f J = rankTestMean b' g J) := by
  have hH := (location_end_step_properties hs hCase ε hε hε₁).mono fun _ h => h.1
  obtain ⟨_,_,_,_,hComp⟩ := location_rank_comparison hs hCase hLoc
  filter_upwards [hH,hLoc.1,central_likelihood_ranks hs hCase hLoc hH,
    (location_band_scale hs hCase hLoc).1,hComp] with i hh hLoc hRanks hBand hComp
  intro a h b b' f g hd
  have hn : a.n ≤ a.r*a.d := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hWidth : b'.m = b.m-h := auxiliary_width_eq a (K i) h hh
  have hm : b.m ≤ a.n := hLoc.2.le
  have hm' : b'.m ≤ (auxiliaryParameters a h).n := hWidth.trans_le ((Nat.sub_le _ _).trans (hm.trans hn))
  have hM : b'.m ≤ b.m := hWidth.trans_le (Nat.sub_le _ _)
  have hN : b.N ≤ b'.N := by
    change a.n-b.m ≤ (a.r*a.d)-b'.m
    omega
  have hSub : b.m-b'.m = h := by
    rw [hWidth,Nat.sub_sub_self]
    exact hh.trans (Nat.le_add_right _ _)
  have hlCast : a.n = b.m+b.N := (Nat.add_sub_of_le hm).symm
  have hLCast : b'.m+b'.N = (auxiliaryParameters a h).n := Nat.add_sub_of_le hm'
  have hg : g =
      cast (congrArg Test hLCast) (auxiliaryTest (m' := b'.m) (N' := b'.N)
        (cast (congrArg Test hlCast) f)) := by
    unfold g locationAuxiliaryTest
    rw [dite_eq_left hm,dite_eq_left hm']
    rfl
  have hBound (X : Row (auxiliaryParameters a h).n) (hX : X ∈ slice (auxiliaryParameters a h).n a.d) :
      0 ≤ g X ∧ g X ≤ cappedTest hd h f X := by
    rw [hg]
    exact ⟨transport_auxiliary_nonneg hlCast hLCast f (hf.1 i) X hX,
      (transport_auxiliary_capped hlCast hLCast hM hN hd f (hf.1 i) X hX).trans_eq
        (congrArg (fun k : ℕ => cappedTest hd k f X) hSub)⟩
  refine ⟨hBound,fun X hX => ⟨(hBound X hX).1,(hBound X hX).2.trans
    ((capped_test_shifted hd h f (hf.1 i)).1 X hX).2⟩,?_⟩
  intro j hj
  have hJr : |(j:ℝ)| ≤ (locationBandRadius (K i):ℝ) := by exact_mod_cast hj
  have hG : (K i:ℝ)/3 ≤ b.g := hComp.2.2.1
  have hJb : |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) :=
    hJr.trans (hBand.2.trans (le_min (by linarith only [Nat.cast_nonneg (α := ℝ) (K i)]) (by linarith only [hG])))
  obtain ⟨⟨X,hX⟩,⟨Y,hY⟩⟩ := hRanks j hJb
  let k := prefixCount b.m X
  let l := a.d-k
  have hX' : X ∈ slice a.n a.d := (mem_filter.mp hX).1
  have hY' : Y ∈ slice (auxiliaryParameters a h).n a.d := (mem_filter.mp hY).1
  have heK : (k:ℤ)-b.K = j := (mem_filter.mp hX).2
  have heY : ((prefixCount b'.m Y:ℕ):ℤ)-b.K = j := (mem_filter.mp hY).2
  have hYP : prefixCount b'.m Y = k := by omega
  have hk : k ≤ b'.m := by
    rw [← hYP]
    unfold prefixCount
    exact (card_le_card inter_subset_right).trans_eq (card_initialSegment hm')
  have hkd : k ≤ a.d := (card_le_card inter_subset_left).trans_eq (mem_slice.mp hX')
  have hl : l ≤ b.N := by
    have he := suffix_count_inter_compl (b := b.m) X (mem_slice.mp hX')
    have hSub := card_le_card (inter_subset_right (s₁ := X) (s₂ := (initialSegment a.n b.m)ᶜ))
    rw [he,card_compl,card_initialSegment hm,Fintype.card_fin] at hSub
    exact hSub
  have hKl : k+l = a.d := Nat.add_sub_of_le hkd
  have heJ' : (k:ℤ)-b'.K = j := heK
  have h₁ : b.rank j = naturalRank a.n a.d b.m k := heK ▸ signed_rank_eq_natural_rank b k
  have h₂ : b'.rank j = naturalRank (auxiliaryParameters a h).n a.d b'.m k :=
    heJ' ▸ signed_rank_eq_natural_rank b' k
  unfold rankTestMean
  rw [h₁,h₂,hg,← hKl]
  exact (transport_auxiliary_rank_mean hlCast hLCast hM hN hk hl f).symm

end Window.Location
