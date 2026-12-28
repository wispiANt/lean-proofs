module

public import Joined.Recover.GridLoss
public import Joined.Recover.RankGridOscillation

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1550000 in
/-- Count rows whose bounded local rank has too much oscillation in one
interval of the split grid. The interval stays on one side of the cut. -/
theorem local_grid_interval_count (a : Parameters) (J Y B u g : ℕ)
    (ha : a.Valid) (hSetup : LocalRankSetup a J Y) (hJ : J ∈ feasibleWidths a)
    (hv : 0 < a.ϑ) (hB : B ≤ J)
    (hu : u ≤ a.n) (huG : u+g ≤ a.n) (hSide : u < width a J → u+g ≤ width a J)
    (hShortL : 2*g ≤ width a J) (hShortR : 2*g ≤ a.n-width a J)
    {ε ς : ℝ} (hε : 0 < ε) (hς : 0 < ς)
    (hG : (g : ℝ) ≤ ς*(a.r : ℝ)/a.ϑ^2) (hSc : ε*a.ϑ ≤ 4*ς)
    (hDrift : ∀ k l : ℕ, k+l=a.d → |((k : ℤ)-J)| ≤ B →
      |(k : ℝ)/width a J-1/(a.r : ℝ)| *(g : ℝ) ≤ ε/(2*a.ϑ) ∧
      |(l : ℝ)/(a.n-width a J : ℕ)-1/(a.r : ℝ)| *(g : ℝ) ≤ ε/(2*a.ϑ)) :
    (((slice a.n a.d).filter (fun X => |(((prefixCount (width a J) X : ℕ) : ℤ)-J)| ≤ B ∧
      ∃ y : Fin (g+1), ε < a.ϑ*
        |centeredAtWidth a X (u+y.val)-centeredAtWidth a X u|)).card : ℝ) ≤
      (2*(B : ℝ)+1)*peakAtom a*Real.exp (3*a.ϑ*B)*(2*Real.exp (-(ε^2/(1728*ς)))) := by
  classical
  let b := Split.pure a J
  let v := a.ϑ
  let P (X : Row a.n) := |(((prefixCount (width a J) X : ℕ) : ℤ)-J)| ≤ B ∧
    ∃ y : Fin (g+1), ε < v*|centeredAtWidth a X (u+y.val)-centeredAtWidth a X u|
  letI : DecidablePred P := Classical.decPred P
  let T := ε/(2*v)
  have hT : 0 ≤ T := by dsimp [T,v]; positivity
  have hr : 0 < a.r := by have := ha.1; omega
  have hbP : ∀ j : ℤ, |j| ≤ B → density (b.rank j) P ≤
      2*Real.exp (-(ε^2/(1728*ς))) := by
    intro j hj
    by_cases hR : (b.rank j).Nonempty
    · have hh := rank_bounds hSetup.cut_lt.le hSetup.inside_le hR
      let k := (j+(J : ℤ)).toNat
      have hk₀ : (k : ℤ)=j+(J : ℤ) := by
        exact Int.toNat_of_nonneg (by have hn : 0 ≤ (J : ℤ)+j := hh.1; omega)
      have hk : k ≤ a.d := by
        have hJD : J ≤ a.d := hSetup.inside_le
        have h : b.g+J=a.d := Nat.sub_add_cancel hJD
        have hl := hh.2.2.1
        omega
      let l := a.d-k
      have hkl : k+l=a.d := Nat.add_sub_of_le hk
      have hej : (k : ℤ)-J=j := by omega
      have hkJ : |((k : ℤ)-J)| ≤ B := by rwa [hej]
      have hk₂ : k ≤ 2*J := by
        have h := (abs_le.mp hj).2
        have hb : (B : ℤ) ≤ J := by exact_mod_cast hB
        omega
      have hN : (b.rank ((k : ℤ)-J)).Nonempty := by rwa [hej]
      have ⟨hkl₀,hll₀⟩ := rank_local_size_bounds b hSetup.cut_lt.le hSetup.inside_le k hk hN
      have ⟨hpL,hpR⟩ := hSetup.rates k l hkl hk₂
      have ⟨hDL,hDR⟩ := hDrift k l hkl hkJ
      by_cases hg : g=0
      · have he : (b.rank j).filter P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro X hX
          obtain ⟨y,hy⟩ := (mem_filter.mp hX).2.2
          have hzero : y.val=0 := by have := y.isLt; omega
          simp [hzero] at hy
          exact hε.not_ge hy.le
        rw [density,he,card_empty,Nat.cast_zero,zero_div]
        positivity
      · rw [← hej]
        have hScale := grid_probability_scale hv hε hς hr (show 0 < g by omega) hG hSc
        by_cases huL : u < width a J
        · let Q (X : Row a.n) := ∃ y : Fin (g+1), 2*T ≤
            |centeredAtWidth a X (u+y.val)-centeredAtWidth a X u|
          have hm := rank_left_interval_tail a J k l u g hr hSetup.cut_lt.le hkl₀ hkl
            hpL huL (hSide huL) hShortL hT hDL
          refine (rank_density_mono _ P Q ?_).trans (hm.trans hScale)
          intro X _ hX
          obtain ⟨y,hy⟩ := hX.2
          refine ⟨y,?_⟩
          have he : 2*T=ε/v := by dsimp [T]; ring
          rw [he]
          apply (div_le_iff₀ hv).mpr
          nlinarith only [hy]
        · let u' := u-width a J
          have hmu : width a J ≤ u := by omega
          have he : width a J+u'=u := Nat.add_sub_of_le hmu
          have hu'G : u'+g ≤ a.n-width a J := by dsimp [u']; omega
          by_cases hEnd : u' < a.n-width a J
          · let Q (X : Row a.n) := ∃ y : Fin (g+1), 2*T ≤
              |centeredAtWidth a X (width a J+(u'+y.val))-centeredAtWidth a X (width a J+u')|
            have hm := rank_right_interval_tail a J k l u' g hr hSetup.cut_lt.le hll₀ hkl
              hpR hEnd hu'G hShortR hT hDR
            refine (rank_density_mono _ P Q ?_).trans (hm.trans hScale)
            intro X _ hX
            obtain ⟨y,hy⟩ := hX.2
            refine ⟨y,?_⟩
            change 2*T ≤ |_ - _|
            rw [← Nat.add_assoc,he,show 2*T=ε/v by dsimp [T]; ring]
            apply (div_le_iff₀ hv).mpr
            nlinarith only [hy]
          · omega
    · have he : b.rank j = ∅ := not_nonempty_iff_eq_empty.mp hR
      change density (b.rank j) P ≤ _
      rw [he]
      simp [density,Real.exp_nonneg]
  have hh := local_rank_event_bound a J Y B ha hSetup hJ hv P
    (by positivity : 0 ≤ 2*Real.exp (-(ε^2/(1728*ς)))) (fun _ _ hX => hX.1) hbP
  convert hh using 2 <;> try rfl
  apply congrArg card
  ext X
  simp only [mem_filter,P,v]

end Window.Recover
