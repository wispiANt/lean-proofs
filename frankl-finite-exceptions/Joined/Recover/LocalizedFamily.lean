module

public import Joined.Recover.BenchmarkLimit
public import Joined.Recover.ClassCellRef
public import Joined.Recover.Lemma103
public import Joined.Recover.LocalizationTail

@[expose] public section

open Filter Finset Classical
open scoped Topology

namespace Window.Recover

/-- The common-center row properties used for the grid and median
arguments of §10. -/
structure LocalizedAt (a : Parameters) (D F : Family a.n) (J : ℕ) (H : ℝ) : Prop where
  subset : F ⊆ D
  barrier : ∀ X ∈ F, ∀ v ≤ a.n,
    a.ϑ*|(v : ℝ)-width a J|/(4*a.r)-4*H/a.ϑ ≤ centeredAtWidth a X v
  nearby : ∀ X ∈ F, nearbyClass a (13*H) J X

set_option maxHeartbeats 1600000 in
/-- Localization with a single reference width and an exponentially
small proportion of discarded rows. -/
theorem eventually_localized_family :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ (s : Sequence) (ρ : ℕ → ℝ), s.Base → DeviationRegime s →
        (∀ i, 0 < ρ i) → LocalWidthScale s ρ →
        ∀ (H : ℕ), 1 ≤ H → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in atTop,
            let a := s.params i
            let D := s.family i
            ∃ J : ℕ, InLocalWindow a (ρ i) J ∧
              |(width a J : ℝ)-a.w| ≤ 2*ρ i*a.w ∧ ∃ F : Family a.n,
              LocalizedAt a D F J H ∧
              ((D \ F).card : ℝ) ≤ (A*Real.exp (-c*H)+ε)*(D.card : ℝ) := by
  obtain ⟨C,c,hC,hc,hcount⟩ := local_counts_exp
  let K : ℝ := 26*C*((2+2/c)/(1-Real.exp (-c/2)))+C*(2+2/c)
  have hDen : 0 < 1-Real.exp (-c/2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hc]))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨4*K,c/2,by positivity,by positivity,?_⟩
  intro s ρ hb hd hρp hρ H hH ε hε
  let v (i : ℕ) := (s.params i).ϑ
  have hθ := width_deviation_scale s hb hd
  have hW := (width_deviation_divergence s hb hd).2.2
  filter_upwards [hcount s ρ hb hd hρ,
    eventually_deviation_benchmark s hb hd ρ hρp hρ (by norm_num : (0 : ℝ) < 1/2) (by norm_num),
    hθ.1,hθ.2.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    hρ.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hb.2.1.eventually (eventually_ge_atTop 3),
    hW.eventually (eventually_ge_atTop (H : ℝ)),hρ.2.2 (ε/4) (by positivity),
    eventually_local_peak s hb hd ρ hρ] with i hcnt hBench hv hsmall hρi hR hWi hMass hPeak
  let a := s.params i
  let D := s.family i
  let v := a.ϑ
  change 0 < v at hv
  change v < 1/2 at hsmall
  change 3 ≤ a.r at hR
  change (H : ℝ) ≤ a.W at hWi
  obtain ⟨ha,_,_,_,hShift,hAdm,_⟩ := hb.1 i
  have ht : 0 < a.t := ha.2.1
  have hSlice : D ⊆ slice a.n a.d := fun X hX => mem_slice.mpr (hAdm.1 X hX)
  have hW₀ : 0 ≤ a.W := (Nat.cast_nonneg H).trans hWi
  have hR' : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hwp : 0 ≤ a.w := by
    change 0 ≤ (a.r : ℝ)*a.W
    positivity
  obtain ⟨J,hJ⟩ := choose_local_class ht hShift hAdm
  let S := D.filter (fun X => |(width a (J X) : ℝ)-a.w| ≤ 2*ρ i*a.w)
  have hS : S ⊆ D := filter_subset _ _
  have hS' (X : Row a.n) (hX : X ∈ S) : J X ∈ feasibleWidths a ∧
      prefixCount (width a (J X)) X=J X := hJ X (hS hX)
  let g := ⌊1/v^2⌋₊
  have hg' : (g : ℝ) ≤ 1/v^2 := Nat.floor_le (by positivity)
  have hg₁ : 1 ≤ 2*v^2*g := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hv)).mp (Nat.lt_floor_add_one (1/v^2))
    change 1 < ((g : ℝ)+1)*v^2 at h
    have hh := mul_le_mul hsmall.le hsmall.le hv.le (by norm_num : (0 : ℝ) ≤ 1/2)
    nlinarith only [h,hh]
  have hg : 0 < g := by
    by_contra! hn
    have he : g=0 := by omega
    norm_num [he] at hg₁
  obtain ⟨ref,hRef,hInj⟩ := choose_class_cell_references S J hS' g hg hg'
  have hLoc (K₀ : ℕ) (hK₀ : K₀ ∈ S.image ref) : InLocalWindow a (ρ i) K₀ := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hK₀
    obtain ⟨Z,hZ,hz⟩ := mem_image.mp (hRef X hX).1
    refine ⟨hz ▸ (hS' Z hZ).1,?_⟩
    rw [← hz]
    refine ((mem_filter.mp hZ).2).trans ?_
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_nonneg (hρp i).le hwp]
  have hRefDist (j : ℕ) (hj : j ∈ S.image ref) : |(width a j : ℝ)-a.w| ≤ 2*ρ i*a.w := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hj
    obtain ⟨Z,hZ,hz⟩ := mem_image.mp (hRef X hX).1
    rw [← hz]
    exact (mem_filter.mp hZ).2
  have habs (j k : ℕ) : |(width a j : ℝ)-width a k|=(a.r : ℝ)*|(j : ℝ)-k| := by
    rw [width,width]
    push_cast
    rw [show (a.t : ℝ)+a.r*j-(a.t+a.r*k)=a.r*((j : ℝ)-k) by ring,abs_mul,abs_of_pos hR']
  have hDiam (j : ℕ) (hj : j ∈ S.image ref) (k : ℕ) (hk : k ∈ S.image ref) :
      |(j : ℝ)-k| ≤ a.W := by
    have ht := abs_sub_le (width a j : ℝ) a.w (width a k)
    rw [habs,abs_sub_comm a.w (width a k : ℝ)] at ht
    apply le_of_mul_le_mul_left _ hR'
    have hh := ht.trans (add_le_add (hRefDist j hj) (hRefDist k hk))
    have hρ' := mul_le_mul_of_nonneg_right hρi.le hwp
    change (a.r : ℝ)*|(j : ℝ)-k| ≤ a.w
    linarith only [hh,hρ',hwp]
  let T := S.filter (fun X => (H : ℝ) ≤ barrierHeight a (ref X) X)
  let F := S \ T
  have hT := localization_tail hS (hS.trans hSlice) ref hg hg₁ hInj
    (fun X hX => (hRef X hX).2.2) hDiam hR hv hW₀ hShift hAdm
    (A := C*peakAtom a/v) (c := c)
    (by positivity [(peak_atom_positive a ha).le]) hc
    (fun j hj h hh hw => (hcnt j (hLoc j hj) h hh hw).trans_eq (by ring)) H hWi
  have hP : 0 < peakAtom a := peak_atom_positive a ha
  have hDV : peakAtom a ≤ 4*v*(D.card : ℝ) := by
    change (1-1/2)*peakAtom a ≤ 2*v*(D.card : ℝ) at hBench
    linarith only [hBench]
  have hT' : (T.card : ℝ) ≤ 4*K*Real.exp (-(c/2)*H)*(D.card : ℝ) := by
    have hh : peakAtom a/v ≤ 4*(D.card : ℝ) := (div_le_iff₀ hv).mpr (by convert hDV using 1 <;> ring)
    have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ K*Real.exp (-(c/2)*H) by positivity)
    change (T.card : ℝ) ≤ _ at hT
    calc
      _ ≤ _ := hT
      _ = (peakAtom a/v)*(K*Real.exp (-(c/2)*H)) := by unfold K; ring
      _ ≤ _ := h
      _ = _ := by ring
  have hFar : ((D \ S).card : ℝ) ≤ ε*(D.card : ℝ) := by
    have hS₀ : D \ S = D.filter (fun X => ((2 : ℕ) : ℝ)*ρ i*a.w < |(width a (J X) : ℝ)-a.w|) := by
      ext X
      simp only [Finset.mem_sdiff,S,mem_filter,not_and,not_le,Nat.cast_ofNat]
      tauto
    rw [hS₀]
    refine (distant_class_count hSlice J hJ (ρ i)).trans ?_
    change |distantAtomMass a (ρ i)| ≤ ε/4*|peakAtom a| at hMass
    rw [abs_of_pos hP] at hMass
    have hScale := mul_le_mul_of_nonneg_left hDV (show 0 ≤ ε/4 by positivity)
    have hvD : v*(D.card : ℝ) ≤ D.card :=
      (mul_le_mul_of_nonneg_right (show v ≤ 1 by linarith only [hsmall]) (Nat.cast_nonneg _)).trans_eq
        (one_mul _)
    have hvD' := mul_le_mul_of_nonneg_left hvD hε.le
    nlinarith only [(le_abs_self _).trans hMass,hScale,hvD']
  have hLoss : ((D \ F).card : ℝ) ≤ (4*K*Real.exp (-(c/2)*H)+ε)*(D.card : ℝ) := by
    have hsub : D \ F ⊆ (D \ S) ∪ T := by
      intro X hX
      obtain ⟨hXD,hXF⟩ := Finset.mem_sdiff.mp hX
      by_cases hx : X ∈ S
      · exact mem_union_right _ (by by_contra hn; exact hXF (Finset.mem_sdiff.mpr ⟨hx,hn⟩))
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hXD,hx⟩)
    have hh : ((D \ F).card : ℝ) ≤ ((D \ S).card : ℝ)+(T.card : ℝ) :=
      by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact hh.trans ((add_le_add hFar hT').trans_eq (by ring))
  rcases F.eq_empty_or_nonempty with hF | hF
  · obtain ⟨j,hj,_,hWidth⟩ := hPeak
    have hLocal : InLocalWindow a (ρ i) j := by
      refine ⟨hj,hWidth.trans ?_⟩
      norm_num only [Nat.cast_ofNat]
      nlinarith only [mul_nonneg (hρp i).le hwp]
    refine ⟨j,hLocal,hWidth,F,⟨sdiff_subset.trans hS,?_,?_⟩,hLoss⟩
    · simp [hF]
    · simp [hF]
  · obtain ⟨Z,hZ⟩ := hF
    have hZs : Z ∈ S := (Finset.mem_sdiff.mp hZ).1
    let M := ref Z
    have hbarr (X : Row a.n) (hX : X ∈ F) : barrierHeight a (ref X) X ≤ H := by
      obtain ⟨hXS,hXT⟩ := Finset.mem_sdiff.mp hX
      exact (lt_of_not_ge (fun h => hXT (mem_filter.mpr ⟨hXS,h⟩))).le
    refine ⟨M,hLoc _ (mem_image_of_mem _ hZs),hRefDist _ (mem_image_of_mem _ hZs),F,⟨sdiff_subset.trans hS,?_,?_⟩,hLoss⟩
    · intro X hX v hn
      exact recenter_barrier hR hv hShift hAdm (hS (Finset.mem_sdiff.mp hX).1) (hS hZs)
        (hbarr X hX) (hbarr Z hZ) hn
    · intro X hX
      have hXS := (Finset.mem_sdiff.mp hX).1
      obtain ⟨j,hj,hjDist,hjZero⟩ := (hRef X hXS).2.2
      have hW := width_separation a D hR hShift hAdm X Z (hS hXS) (hS hZs) a.ϑ H
        (width a (ref X)) (width a M) hv
        (fun _ hn => prefix_lower_of_barrier hv (hbarr X hX) hn)
        (fun _ hn => prefix_lower_of_barrier hv (hbarr Z hZ) hn)
      rw [habs,show (12 : ℝ)*a.r*H/a.ϑ^2=(a.r : ℝ)*(12*H/a.ϑ^2) by ring] at hW
      have hDist := le_of_mul_le_mul_left hW hR'
      refine ⟨j,hj,?_,hjZero⟩
      have hh := (abs_sub_le (j : ℝ) (ref X) M).trans (add_le_add hjDist hDist)
      refine hh.trans ?_
      have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have he := div_le_div_of_nonneg_right hH' (sq_nonneg a.ϑ)
      linarith only [he,show (13 : ℝ)*H/a.ϑ^2=12*H/a.ϑ^2+H/a.ϑ^2 by ring]

end Window.Recover
