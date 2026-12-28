module

public import Joined.Recover.GridFilteredPrice
public import Joined.Recover.GridScale
public import Joined.Recover.LocalGridCount
public import Joined.Recover.TwoSidedGrid

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- The grid support and common price needed for the pure-width median. -/
structure PricedGrid (a : Parameters) (F : Family a.n) (J R : ℕ)
    (ε : ℝ) (G : Finset ℕ) (p : G → ℝ) : Prop where
  support : ∀ j ∈ G, |(j : ℝ)-width a J| ≤ R
  nonneg : ∀ j, 0 ≤ p j
  total : (∑ j, p j)=1
  threshold : ∀ X ∈ F, ∑ j : G, p j*centeredAtWidth a X j.val ≤ 2*ε/a.ϑ

set_option maxHeartbeats 1700000 in
/-- Build the grid and its price for any localized subfamily whose
reference ranks have already been truncated. -/
theorem price_local_grid {a : Parameters} {D S : Family a.n} {J R g B Y : ℕ}
    {H T ς ε : ℝ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hς : 0 < ς) (hε : 0 < ε)
    (hεg : 6*ς ≤ ε) (hεv : ε*a.ϑ ≤ 4*ς)
    (ha : a.Valid) (hr : 0 < a.r) (hShift : Shifted D) (hAdm : Admissible a D)
    (hJ : J ∈ feasibleWidths a) (hSetup : LocalRankSetup a J Y)
    (hScale : GridScale a J H T ς R g B) (hLoc : LocalizedAt a D S J H)
    (hRank : ∀ X ∈ S, |(((prefixCount (width a J) X : ℕ) : ℤ)-J)| ≤ B)
    (hcard₀ : (72*H/ς+5 : ℝ) ≤ a.r)
    (hcard : (4*H+2*ε)*(72*H/ς+5) < (a.r : ℝ)*ε)
    (hLoss : (72*H/ς+4)*(2*(B : ℝ)+1)*peakAtom a*Real.exp (3*a.ϑ*B)*
      (2*Real.exp (-(ε^2/(1728*ς)))) < S.card) :
    ∃ F : Family a.n, F ⊆ S ∧
      ((S \ F).card : ℝ) ≤ (72*H/ς+4)*(2*(B : ℝ)+1)*peakAtom a*
        Real.exp (3*a.ϑ*B)*(2*Real.exp (-(ε^2/(1728*ς)))) ∧
      ∃ (G : Finset ℕ) (p : G → ℝ), PricedGrid a F J R ε G p := by
  classical
  let v := a.ϑ
  let m := width a J
  let lo := m-R
  let hi := m+R
  let G := splitPrefixGrid lo m hi g
  let len := splitGridLength m hi g
  let P := 2*Real.exp (-(ε^2/(1728*ς)))
  let M := (2*(B : ℝ)+1)*peakAtom a*Real.exp (3*v*B)*P
  have hM : 0 ≤ M := by dsimp [M,P]; positivity [(peak_atom_positive a ha).le]
  have hm : R ≤ m := by have h := hScale.left_room; change 3*R ≤ m at h; omega
  have hmN : hi ≤ a.n := by
    have h := hScale.right_room
    have hn : m ≤ a.n := hSetup.cut_lt.le
    change 3*R ≤ a.n-m at h
    dsimp [hi]
    omega
  have hG := splitPrefixGrid_subset_Icc (g := g) (Nat.sub_le m R) (Nat.le_add_right m R)
  have hG' (j : ℕ) (hj : j ∈ G) : lo ≤ j ∧ j ≤ hi := mem_Icc.mp (hG hj)
  have hPref (j : ℕ) (hj : j ∈ G) : j ≤ a.n := ((hG' j hj).2).trans hmN
  have hRatio : ((R/g : ℕ) : ℝ) ≤ 36*H/ς := by
    have hg : (0 : ℝ) < g := by exact_mod_cast hScale.step_pos
    have hv := hScale.tilt_pos
    have hR := (le_div_iff₀ (sq_pos_of_pos hv)).mp hScale.radius_upper
    have hS := (div_le_iff₀ (show 0 < 2*v^2 by positivity)).mp hScale.step_lower
    have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ 18*H by linarith only [hH])
    have hh : (R : ℝ)*ς ≤ 36*H*g := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
      have hs := mul_le_mul_of_nonneg_right hR hς.le
      nlinarith only [hs,h]
    have hr : (R : ℝ)/g ≤ 36*H/ς := (div_le_div_iff₀ hg hς).mpr hh
    exact ((le_div_iff₀ hg).mpr (by exact_mod_cast Nat.div_mul_le_self R g)).trans hr
  have hCard : (G.card : ℝ) ≤ 72*H/ς+4 := by
    have h := splitPrefixGrid_card lo m hi g
    change G.card ≤ (m-lo)/g+(hi-m)/g+4 at h
    rw [show m-lo=R by dsimp [lo]; omega,show hi-m=R by dsimp [hi]; omega] at h
    have hh : (G.card : ℝ) ≤ (R/g : ℕ)+(R/g : ℕ)+4 := by exact_mod_cast h
    have he : 72*H/ς+4=36*H/ς+36*H/ς+4 := by ring
    rw [he]
    linarith only [hh,hRatio]
  have hOutside (u : ℕ) (h : u < lo ∨ hi < u) :
      0 < v*|(u : ℝ)-m|/(4*a.r)-4*H/v := by
    have hA : (R : ℝ) ≤ |(u : ℝ)-m| := by
      rcases h with h | h
      · have hh : (u : ℝ)+R ≤ m := by exact_mod_cast (show u+R ≤ m by dsimp [lo] at h; omega)
        exact (show (R : ℝ) ≤ -((u : ℝ)-m) by linarith only [hh]).trans (neg_le_abs _)
      · have hh : (m : ℝ)+R ≤ u := by exact_mod_cast h.le
        exact (show (R : ℝ) ≤ (u : ℝ)-m by linarith only [hh]).trans (le_abs_self _)
    have hv := hScale.tilt_pos
    have hR := (div_le_iff₀ (sq_pos_of_pos hv)).mp (hScale.radius_lower.trans hA)
    have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ hv (show 0 < 4*(a.r : ℝ) by positivity)]
    have hh : 0 < H*(a.r : ℝ) := mul_pos (by linarith only [hH]) hr₀
    nlinarith only [hR,hh]
  have hGrid (u : ℕ) (_ : u ≤ a.n) :
      0 < v*|(u : ℝ)-m|/(4*a.r)-4*H/v ∨ ∃ j ∈ G, j ≤ u ∧ u-j ≤ len j := by
    by_cases hlo : lo ≤ u
    · by_cases hhi : u ≤ hi
      · exact Or.inr (splitPrefixGrid_cover (Nat.sub_le m R) (Nat.le_add_right m R) hScale.step_pos hlo hhi)
      · exact Or.inl (hOutside u (Or.inr (lt_of_not_ge hhi)))
    · exact Or.inl (hOutside u (Or.inl (lt_of_not_ge hlo)))
  have hLocal (j : ℕ) (hj : j ∈ G) :
      ((S.filter (fun X => ∃ y : Fin (len j+1), ε < v*
        |centeredAtWidth a X (j+y.val)-centeredAtWidth a X j|)).card : ℝ) ≤ M := by
    have hlen : len j ≤ g := splitGridLength_base m hi g j
    have hlenR := hlen.trans hScale.step_le
    have hSide : j < m → j+len j ≤ m := by
      intro hjm
      have h := min_le_right g (m-j)
      dsimp [len]
      rw [splitGridLength,ite_eq_left hjm]
      omega
    have hAdd : j+len j ≤ a.n := by
      by_cases hjm : j < m
      · exact (hSide hjm).trans hSetup.cut_lt.le
      · have hh := min_le_right g (hi-j)
        have huh := (hG' j hj).2
        have he : len j=min g (hi-j) := ite_eq_right hjm
        omega
    have hD (k l : ℕ) (hkl : k+l=a.d) (hk : |((k : ℤ)-J)| ≤ B) :
        |(k : ℝ)/m-1/(a.r : ℝ)| *(len j : ℝ) ≤ ε/(2*v) ∧
        |(l : ℝ)/(a.n-m : ℕ)-1/(a.r : ℝ)| *(len j : ℝ) ≤ ε/(2*v) := by
      obtain ⟨hL,hR⟩ := hScale.drift k l hkl hk
      have hG := (Nat.cast_le.mpr hlen).trans hScale.step_upper
      have hv := hScale.tilt_pos
      have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
      have hq : (3*v/a.r)*(ς*a.r/v^2) ≤ ε/(2*v) := by
        have he : (3*v/a.r)*(ς*a.r/v^2)=3*ς/v := by field_simp [hv.ne',hr₀.ne']
        rw [he]
        exact (div_le_div_of_nonneg_right (show 3*ς ≤ ε/2 by linarith only [hεg]) hv.le).trans_eq
          (by ring)
      exact ⟨(mul_le_mul hL hG (Nat.cast_nonneg _) (by positivity)).trans hq,
        (mul_le_mul hR hG (Nat.cast_nonneg _) (by positivity)).trans hq⟩
    have h := local_grid_interval_count a J Y B j (len j) ha hSetup hJ hScale.tilt_pos
      hScale.rank_initial (hPref j hj) hAdd hSide
      (by have h := hScale.left_room; omega) (by have h := hScale.right_room; omega)
      hε hς ((Nat.cast_le.mpr hlen).trans hScale.step_upper) hεv hD
    have hsub : S.filter (fun X => ∃ y : Fin (len j+1), ε < v*
        |centeredAtWidth a X (j+y.val)-centeredAtWidth a X j|) ⊆
        (slice a.n a.d).filter (fun X => |(((prefixCount m X : ℕ) : ℤ)-J)| ≤ B ∧
          ∃ y : Fin (len j+1), ε < v*|centeredAtWidth a X (j+y.val)-centeredAtWidth a X j|) := by
      intro X hX
      obtain ⟨hX₀,hP⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨mem_slice.mpr (hAdm.1 X (hLoc.subset hX₀)),hRank X hX₀,hP⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans h
  have hcardG : G.card+1 ≤ a.r := by
    exact_mod_cast (show (G.card : ℝ)+1 ≤ a.r by linarith only [hCard,hcard₀])
  have hcardG' : (4*H+2*ε)*(G.card+1 : ℕ) < (a.r : ℝ)*ε := by
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (G.card : ℝ)+1 ≤ 72*H/ς+5 by linarith only [hCard])
      (show 0 ≤ 4*H+2*ε by linarith only [hH,hε])
    exact h.trans_lt hcard
  have hLossG : (G.card : ℝ)*M < S.card := by
    refine (mul_le_mul_of_nonneg_right hCard hM).trans_lt ?_
    dsimp [M,P]
    convert hLoss using 1 <;> ring
  obtain ⟨F,hFS,hDiff,p,hp,hp₁,hpF⟩ := filtered_grid_price hLoc hShift hAdm hM
    (by linarith only [hH]) hε hr hScale.tilt_pos G len hGrid hPref hcardG hcardG' hLossG hLocal
  refine ⟨F,hFS,?_,G,p,⟨?_,hp,hp₁,hpF⟩⟩
  · exact hDiff.trans ((mul_le_mul_of_nonneg_right hCard hM).trans_eq (by dsimp [M,P]; ring))
  · intro j hj
    obtain ⟨hl,hh⟩ := hG' j hj
    have hLo : m ≤ j+R := by dsimp [lo] at hl; omega
    have hHi : j ≤ m+R := hh
    have hLo' : (m : ℝ) ≤ (j : ℝ)+R := by exact_mod_cast hLo
    have hHi' : (j : ℝ) ≤ (m : ℝ)+R := by exact_mod_cast hHi
    exact abs_le.mpr ⟨by linarith only [hLo'],by linarith only [hHi']⟩

end Window.Recover
