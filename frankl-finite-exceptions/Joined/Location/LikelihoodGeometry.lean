module

public import Joined.Location.AuxiliaryWidth
public import Joined.Location.HypergeometricLikelihood

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The two consecutive-rank likelihood factors have denominators
comparable to the two row parts throughout a fixed fractional band.
The outside width change is controlled through beta rather than by a
bound on the absolute excess population. -/
theorem central_likelihood_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let a := s.params i
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      let m₁ := (a.r:ℝ)*b.K/4
      let m₂ := (a.r:ℝ)*b.g/4
      0 < m₁ ∧ 0 < m₂ ∧ b'.m ≤ b.m ∧ b.N ≤ b'.N ∧
      ((b.m:ℝ)-b'.m)/m₁+((b'.N:ℝ)-b.N)/m₂ ≤ C*a.lam/(K i:ℝ) ∧
      ∀ j : ℤ, |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) →
        m₁ ≤ (b'.m:ℝ)-b'.K-j ∧ m₂ ≤ (b.N:ℝ)-b.g+j+1 := by
  obtain ⟨c,C,hc,hC,hC'⟩ := location_rank_comparison hs hCase hLoc
  let C₀ := 4+8*C
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  have hK := location_rank_tendsto hs hCase hLoc
  have hBeta : ∀ᶠ i in atTop, C*(s.params i).ϑ ≤ 1 := by
    have hlim := (theta_width_tendsto hs).const_mul C
    rw [mul_zero] at hlim
    exact (hlim.eventually_lt_const zero_lt_one).mono fun _ h => h.le
  filter_upwards [hC',hh,hLoc.1,hs.2.1.eventually_ge_atTop 8,hK.eventually_gt_atTop 0,hBeta]
    with i hComp hi hPure hR hKi hB
  let a := s.params i
  let b := Split.pure a (K i)
  let a' := auxiliaryParameters a (h i)
  let b' := Split.pure a' (K i)
  let m₁ := (a.r:ℝ)*b.K/4
  let m₂ := (a.r:ℝ)*b.g/4
  have ha : a.Valid := (hs.1 i).1
  have hr : (8:ℝ) ≤ a.r := by exact_mod_cast hR
  have hr₀ : 0 < (a.r:ℝ) := by linarith only [hr]
  have hk : (0:ℝ) < K i := by exact_mod_cast hKi
  have hg : (0:ℝ) < b.g := lt_of_lt_of_le (by positivity : (0:ℝ) < (K i:ℝ)/3) hComp.2.2.1
  have hm₁ : 0 < m₁ := by dsimp [m₁, b, Split.pure]; positivity
  have hm₂ : 0 < m₂ := by dsimp [m₂]; positivity
  have hm : b.m ≤ a.n := hPure.2.le
  have hn : 0 ≤ a.u := (hs.1 i).2.2.1
  have hn' : a.n ≤ a'.n := by
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hn
  have hmb : b'.m = b.m-h i := auxiliary_width_eq a (K i) (h i) hi
  have hmb₀ : b'.m ≤ b.m := hmb ▸ Nat.sub_le _ _
  have hm' : b'.m ≤ a'.n := (hmb₀.trans hm).trans hn'
  have hN' : b.N ≤ b'.N := by
    change a.n-b.m ≤ a'.n-b'.m
    omega
  have hmDiff : (b.m:ℝ)-b'.m = (h i:ℝ) := by
    rw [hmb,Nat.cast_sub (by
      change h i ≤ a.t+a.r*K i
      exact hi.trans (Nat.le_add_right _ _))]
    ring
  have hN0 : (b.N:ℝ) = (a.n:ℝ)-b.m := Nat.cast_sub hm
  have hN0' : (b'.N:ℝ) = (a'.n:ℝ)-b'.m := Nat.cast_sub hm'
  have hNdiff : (b'.N:ℝ)-b.N = (a.u:ℝ)+(h i:ℝ) := by
    have hU : (a.u:ℝ) = (a'.n:ℝ)-a.n := by simp [a',auxiliaryParameters,Parameters.u]
    linarith only [hN0,hN0',hmDiff,hU]
  have hNpos : (0:ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hPure.2
  have hβ₀ : b.β = ((a.t:ℝ)+a.u)/b.N := (width_identities ha (K i) hPure.2 hPure.1).2
  have hβ : b.β ≤ 1 := hComp.2.2.2.2.2.2.trans hB
  have hNg : (a.r:ℝ)*b.g = (1+b.β)*b.N := by
    unfold Split.β Split.e
    field_simp
    ring
  have hNband : (a.r:ℝ)*b.g/2 ≤ b.N := by
    nlinarith only [hNg,mul_nonneg hNpos.le (show 0 ≤ 1-b.β by linarith)]
  have hWeights : ((b.m:ℝ)-b'.m)/m₁+((b'.N:ℝ)-b.N)/m₂ ≤ C₀*a.lam/(K i:ℝ) := by
    have hϑpos : 0 < a.ϑ := (width_parameters ha hn).2.1
    have hLam : 0 ≤ a.lam := by unfold Parameters.lam; positivity
    have hϑ : a.ϑ ≤ 2*a.lam/(K i:ℝ) := by
      have hKW : (K i:ℝ) ≤ 2*a.W := hComp.2.1
      rw [Parameters.W,← mul_div_assoc,le_div_iff₀ hϑpos] at hKW
      exact (le_div_iff₀ hk).2 (by linarith only [hKW])
    have hβN : (a.u:ℝ)+(h i:ℝ) ≤ b.β*b.N := by
      rw [hβ₀,div_mul_cancel₀ _ hNpos.ne']
      have hti : (h i:ℝ) ≤ a.t := by exact_mod_cast hi
      linarith only [hti]
    have hβnonneg : 0 ≤ b.β := by
      rw [hβ₀]
      have hu : (0:ℝ) ≤ a.u := by exact_mod_cast hn
      positivity
    have hNR : (b.N:ℝ) ≤ (a.r:ℝ)*b.g := by
      nlinarith only [hNg,mul_nonneg hNpos.le hβnonneg]
    have hInside : ((b.m:ℝ)-b'.m)/m₁ ≤ 4*a.lam/(K i:ℝ) := by
      rw [hmDiff]
      have hti : (h i:ℝ) ≤ a.t := by exact_mod_cast hi
      refine (div_le_div_of_nonneg_right hti hm₁.le).trans_eq ?_
      dsimp [m₁,b,Split.pure,Parameters.lam]
      field_simp
    have hOutside : ((b'.N:ℝ)-b.N)/m₂ ≤ 8*C*a.lam/(K i:ℝ) := by
      rw [hNdiff]
      refine (div_le_div_of_nonneg_right hβN hm₂.le).trans ?_
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNR hβnonneg) hm₂.le).trans ?_
      have hEq : b.β*((a.r:ℝ)*b.g)/m₂ = 4*b.β := by dsimp [m₂]; field_simp
      rw [hEq]
      have hComp' : b.β ≤ C*a.ϑ := hComp.2.2.2.2.2.2
      nlinarith only [hComp'.trans (mul_le_mul_of_nonneg_left hϑ hC.le),show
        8*C*a.lam/(K i:ℝ) = 4*(C*(2*a.lam/(K i:ℝ))) by ring]
    unfold C₀
    linarith only [hInside,hOutside,show (4+8*C)*a.lam/(K i:ℝ) =
      4*a.lam/(K i:ℝ)+8*C*a.lam/(K i:ℝ) by ring]
  refine ⟨hm₁,hm₂,hmb₀,hN',hWeights,?_⟩
  intro j hj
  have hj₁ := abs_le.mp (hj.trans (min_le_left _ _))
  have hj₂ := abs_le.mp (hj.trans (min_le_right _ _))
  change -((b.g:ℝ)/4) ≤ (j:ℝ) ∧ (j:ℝ) ≤ (b.g:ℝ)/4 at hj₂
  have hM : (a.r:ℝ)*(K i:ℝ) ≤ b'.m := by
    simp only [b',a',Split.pure,width,auxiliaryParameters,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hKr : b'.K = K i := rfl
  change (a.r:ℝ)*(K i:ℝ)/4 ≤ _ ∧ (a.r:ℝ)*b.g/4 ≤ _
  rw [hKr]
  constructor
  · nlinarith only [hM,hj₁.2,mul_nonneg hk.le (show 0 ≤ (a.r:ℝ)-8 by linarith)]
  · nlinarith only [hNband,hj₂.1,mul_nonneg hg.le (show 0 ≤ (a.r:ℝ)-8 by linarith)]

end Window.Location
