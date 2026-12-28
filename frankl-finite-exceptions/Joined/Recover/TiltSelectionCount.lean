module

public import Joined.Recover.LocalBarrierCounts
public import Joined.Recover.TiltSelection
public import Joined.Recover.TiltedFamilyCount

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- The two local populations both have order `r W`. A bound on the sum
of the weights gives the uniform error in the rank change. -/
theorem rank_transfer_error_bound {a : Parameters} {J : ℕ} {H s ε η : ℝ}
    {D : Family a.n} (sel : TiltSelection a D J H s ε η)
    (hr : 0 < a.r) (hv : 0 < a.ϑ) (hW : 0 < a.W) (hε : 0 < ε)
    (hM : (a.r : ℝ)*a.W/2 ≤ width a J)
    (hN : (a.r : ℝ)*a.W/2 ≤ (a.n-width a J : ℕ)) :
    (∑ x, sel.leftWeight x)/(width a J : ℝ) +
      (∑ x, sel.rightWeight x)/(a.n-width a J : ℕ) ≤
        80*H/(a.ϑ^2*a.W) := by
  let U := ∑ x, sel.leftWeight x
  let V := ∑ x, sel.rightWeight x
  have hU : 0 ≤ U := sum_nonneg fun x _ => (sel.leftBounds x).1
  have hV : 0 ≤ V := sum_nonneg fun x _ => (sel.rightBounds x).1
  have hR : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hD : 0 < (a.r : ℝ)*a.W/2 := by positivity
  have hh := add_le_add (div_le_div_of_nonneg_left hU hD hM)
    (div_le_div_of_nonneg_left hV hD hN)
  refine hh.trans ?_
  rw [← add_div]
  refine (div_le_div_of_nonneg_right sel.totalWeight hD.le).trans_eq ?_
  field_simp [hv.ne',hW.ne',hR.ne'] <;> ring

set_option maxHeartbeats 1500000 in
/-- The count after the grid-price and median selection, namely the
geometric threshold calculation in §10(3) with its transfer error. -/
theorem tilt_selection_count {a : Parameters} {D : Family a.n} {J Y : ℕ} {H s ε η : ℝ}
    (ha : a.Valid) (hr : 0 < a.r) (hv : 0 < a.ϑ) (hW : 0 < a.W)
    (hs : 0 ≤ s) (hH : 0 ≤ H) (hε : 0 < ε)
    (hM : (a.r : ℝ)*a.W/2 ≤ width a J)
    (hN : (a.r : ℝ)*a.W/2 ≤ (a.n-width a J : ℕ))
    (hSetup : LocalRankSetup a J Y) (hSlice : D ⊆ slice a.n a.d)
    (sel : TiltSelection a D J H s ε η) :
    let b := Split.pure a J
    let L := centeredRankSlope b
    let E := (80*H*s/ε)/(a.ϑ^2*a.W)
    (sel.family.card : ℝ) ≤
      pureAtom a J/(1-Real.exp (-L))*
        (Real.exp (-s)+Real.exp (3*ε/a.ϑ*L)*expectation (b.rank 0)
          (fun X => Real.exp (-L*sel.noise X))+
          E*Real.exp (L*(s/a.ϑ))) := by
  classical
  dsimp only
  let b := Split.pure a J
  let v := a.ϑ
  let L := centeredRankSlope b
  let E := (80*H*s/ε)/(v^2*a.W)
  let F := sel.family
  let V := ((slice a.n a.d).card : ℝ)
  let f (j : ℤ) := b.W j*density (b.rank j) (· ∈ F)
  let g (k : ℕ) := (k : ℤ)-J
  let I := (range (a.d+1)).image g
  let D := 1-Real.exp (-L)
  have hL : 0 < L := hv.trans_le hSetup.slope_lower
  have hV : 0 < V := by
    have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans ha.2.2
    unfold V
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hd
  have hF : F ⊆ slice a.n a.d := sel.subset.trans hSlice
  have hWeight (j : ℤ) : b.W j ≤ b.W 0*Real.exp (L*j) :=
    rank_exponential_envelope b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
      hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt j
  have hRank (k : ℕ) (X : Row a.n) (hX : X ∈ b.rank (g k)) :
      centeredAtWidth a X (width a J)=((g k : ℤ) : ℝ) := by
    have h₀ : ((prefixCount (width a J) X : ℕ) : ℤ)-J=(k : ℤ)-J := (mem_filter.mp hX).2
    have he : prefixCount (width a J) X=k := by omega
    unfold centeredAtWidth
    rw [he,width]
    push_cast
    unfold g
    push_cast
    have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp [hr'] <;> ring
  have hCount : (F.card : ℝ)/V = ∑ j ∈ I, f j := by
    have h := event_count_over_ranks b (· ∈ F)
    have he : (slice a.n a.d).filter (· ∈ F)=F := filter_mem_eq_inter.trans (inter_eq_right.mpr hF)
    rw [he] at h
    have hInj : Set.InjOn g (range (a.d+1)) := by intro k _ l _ hj; dsimp [g] at hj; omega
    rw [sum_image hInj]
    exact h
  have hBase (j : ℤ) (_ : j ∈ I) : f j ≤ b.W 0*Real.exp (L*j) := by
    unfold f
    have h := rank_density_le_one (b.rank j) (· ∈ F)
    exact ((mul_le_mul_of_nonneg_left h (rankW_nonneg b j)).trans_eq (mul_one _)).trans (hWeight j)
  have hZero (j : ℤ) (hj : j ∈ I) (hcut : s/v < (j : ℝ)) : f j=0 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    have he : (b.rank (g k)).filter (· ∈ F)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact hcut.not_ge ((hRank k X hx) ▸ sel.rankUpper X hy)
    unfold f density
    rw [he,card_empty,Nat.cast_zero,zero_div,mul_zero]
  have hMid (j : ℤ) (hj : j ∈ I) (h₁ : -s/v ≤ (j : ℝ)) (h₂ : (j : ℝ) ≤ s/v) :
      f j ≤ b.W 0*Real.exp (L*j)*
        (density (b.rank 0) (fun X => (j : ℝ)+sel.noise X ≤ 3*ε/v)+E) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hk' : k ≤ a.d := by have := mem_range.mp hk; omega
    let l := a.d-k
    have hkl : k+l=a.d := Nat.add_sub_of_le hk'
    have hE : 0 ≤ E := by dsimp [E]; positivity
    by_cases he : (b.rank (g k)).Nonempty
    · have ⟨hkm,hln⟩ := rank_local_size_bounds b hSetup.cut_lt.le hSetup.inside_le k hk' he
      let φ := sel.leftWeight
      let ψ := sel.rightWeight
      let c := ((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ)
      let t := 2*ε/v-(g k : ℝ)
      have hMono : density (b.rank (g k)) (· ∈ F) ≤ density (b.rank (g k))
          (fun X => sel.noise X ≤ t) := by
        apply rank_density_mono
        intro X hX hF'
        have hh := sel.scoreUpper X hF'
        rw [hRank k X hX] at hh
        dsimp [t]
        linarith only [hh]
      have hCmp := rank_ramp_comparison b hSetup.cut_lt.le k l hkl hSetup.inside_le hkm
        hSetup.inside_lt.le hln hSetup.outside_lt.le φ ψ (fun x => (sel.leftBounds x).1)
        (fun x => (sel.rightBounds x).1) sel.noise c (sel.splitNoise _) t
        (show 0 < ε/v by positivity)
      have hError := rank_transfer_error_bound sel hr hv hW hε hM hN
      change (∑ x, φ x)/(b.m : ℝ)+(∑ x, ψ x)/(b.N : ℝ) ≤ 80*H/(v^2*a.W) at hError
      have hAbs : |(k : ℝ)-b.K| ≤ s/v := by
        have hh : |((g k : ℤ) : ℝ)| ≤ s/v :=
          abs_le.mpr ⟨by simpa only [neg_div] using h₁,h₂⟩
        unfold g at hh
        push_cast at hh
        exact hh
      have hδ : |(k : ℝ)-b.K| *(1/(ε/v))*((∑ x, φ x)/b.m+(∑ x, ψ x)/b.N) ≤ E := by
        have hRate : 0 ≤ (∑ x, φ x)/(b.m : ℝ)+(∑ x, ψ x)/(b.N : ℝ) := by
          exact add_nonneg
            (div_nonneg (sum_nonneg fun x _ => (sel.leftBounds x).1) (Nat.cast_nonneg _))
            (div_nonneg (sum_nonneg fun x _ => (sel.rightBounds x).1) (Nat.cast_nonneg _))
        have he := mul_le_mul
          (mul_le_mul_of_nonneg_right hAbs (by positivity : 0 ≤ 1/(ε/v))) hError hRate
          (by positivity : 0 ≤ s/v*(1/(ε/v)))
        refine he.trans_eq ?_
        unfold E
        field_simp [hv.ne',hε.ne',hW.ne'] <;> ring
      let Q (X : Row a.n) := (g k : ℝ)+sel.noise X ≤ 3*ε/v
      have hQ : density (b.rank 0) (fun X => sel.noise X ≤ t+ε/v) ≤ density (b.rank 0) Q := by
        apply rank_density_mono
        intro X _ hX
        change sel.noise X ≤ 2*ε/v-(g k : ℝ)+ε/v at hX
        change (g k : ℝ)+sel.noise X ≤ 3*ε/v
        linarith only [hX,show 3*ε/v=2*ε/v+ε/v by ring]
      have htest := hMono.trans (hCmp.trans (add_le_add hQ hδ))
      exact mul_le_mul (hWeight _) htest (rank_density_nonneg _ _) (by positivity [rankW_nonneg b 0])
    · have hb := not_nonempty_iff_eq_empty.mp he
      unfold f Split.W
      rw [hb,card_empty,Nat.cast_zero,zero_div,zero_mul]
      have hQ := rank_density_nonneg (b.rank 0) (fun X => (g k : ℝ)+sel.noise X ≤ 3*ε/v)
      exact mul_nonneg (mul_nonneg (rankW_nonneg b 0) (Real.exp_pos _).le) (add_nonneg hQ hE)
  have hSum := tilted_family_count (b.rank 0) sel.noise I f hv hL hSetup.slope_lower
    (rankW_nonneg b 0) hs (by dsimp [E]; positivity) hBase hZero hMid
  have h := (div_le_iff₀ hV).mp (hCount.trans_le hSum)
  have hAtom : b.W 0=pureAtom a J/V := by
    unfold Split.W V
    rw [pure_rank_count a hSetup.inside_le hSetup.cut_lt.le]
  rw [hAtom] at h
  let M := Real.exp (-s)+Real.exp (L*(3*ε/v))*expectation (b.rank 0)
    (fun X => Real.exp (-L*sel.noise X))+E*Real.exp (L*(s/v))
  change (F.card : ℝ) ≤ (pureAtom a J/V)/D*M*V at h
  rw [mul_comm (3*ε/a.ϑ) (centeredRankSlope (Split.pure a J))]
  change (F.card : ℝ) ≤ pureAtom a J/D*M
  exact h.trans_eq (by field_simp [hV.ne'] <;> ring)

end Window.Recover
