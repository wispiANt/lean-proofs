module

public import Joined.Location.LikelihoodGeometry

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

theorem rank_nonempty_of_bounds {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hk : b.K ≤ a.d) (j : ℤ)
    (h₁ : 0 ≤ (b.K:ℤ)+j) (h₂ : (b.K:ℤ)+j ≤ b.m)
    (h₃ : 0 ≤ (b.g:ℤ)-j) (h₄ : (b.g:ℤ)-j ≤ b.N) :
    (b.rank j).Nonempty := by
  let k := ((b.K:ℤ)+j).toNat
  let l := ((b.g:ℤ)-j).toNat
  have hk' : (k:ℤ) = (b.K:ℤ)+j := Int.toNat_of_nonneg h₁
  have hl' : (l:ℤ) = (b.g:ℤ)-j := Int.toNat_of_nonneg h₃
  have hkl : k+l = a.d := by
    have hG : b.g = a.d-b.K := rfl
    omega
  have hOffset : (k:ℤ)-b.K = j := by omega
  have hK₁ : k ≤ b.m := by omega
  have hL₁ : l ≤ b.N := by omega
  apply card_pos.mp
  rw [← hOffset,rank_card b hm k l hkl]
  exact Nat.mul_pos (Nat.choose_pos hK₁) (Nat.choose_pos hL₁)

/-- All integer ranks in the central band are feasible in the two
populations that enter the precision comparison. -/
theorem central_likelihood_ranks {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t) :
    ∀ᶠ i in atTop, let a := s.params i
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      ∀ j : ℤ, |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) →
        (b.rank j).Nonempty ∧ (b'.rank j).Nonempty := by
  obtain ⟨C,hC,hEv⟩ := central_likelihood_geometry hs hCase hLoc hh
  filter_upwards [hEv,hLoc.1,hh] with i hi hk hh
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b := Split.pure a (K i)
  let b' := Split.pure a' (K i)
  have hK : b.K = K i := rfl
  have hK' : b'.K = K i := rfl
  have hD : a'.d = a.d := rfl
  have hG : b'.g = b.g := rfl
  have hn' : a.n ≤ a'.n := by
    have hn := (hs.1 i).2.2.1
    change a.n ≤ a.r*a.d
    exact_mod_cast sub_nonneg.mp hn
  have hm : b.m ≤ a.n := hk.2.le
  have hm' : b'.m ≤ a'.n := (hi.2.2.1.trans hm).trans hn'
  dsimp only
  intro j hj
  have h₁ := abs_le.mp (hj.trans (min_le_left _ _))
  have h₂ := abs_le.mp (hj.trans (min_le_right _ _))
  have hB := hi.2.2.2.2.2 j hj
  have hm₀ := hi.1
  have hN₀ := hi.2.1
  change 0 < (a.r:ℝ)*b.K/4 at hm₀
  change 0 < (a.r:ℝ)*b.g/4 at hN₀
  have hM' : (b'.K:ℝ)+j ≤ b'.m := by
    have hB₁ := hB.1
    change (a.r:ℝ)*b.K/4 ≤ (b'.m:ℝ)-b'.K-j at hB₁
    linarith only [hB₁,hm₀]
  have hN : (b.g:ℝ)-j ≤ b.N := by
    have hB₂ := hB.2
    change (a.r:ℝ)*b.g/4 ≤ (b.N:ℝ)-b.g+j+1 at hB₂
    have hZ : (b.N:ℤ)-b.g+j+1 > 0 := by
      exact_mod_cast hN₀.trans_le (by simpa using hB₂ :
        (a.r:ℝ)*b.g/4 ≤ (b.N:ℝ)-b.g+j+1)
    have hh : (b.g:ℤ)-j ≤ b.N := by omega
    exact_mod_cast hh
  have hLower : 0 ≤ (b.K:ℝ)+j := by
    rw [hK]
    linarith only [h₁.1,Nat.cast_nonneg (α:=ℝ) (K i)]
  have hLower' : 0 ≤ (b.g:ℝ)-j := by
    change -((b.g:ℝ)/4) ≤ (j:ℝ) ∧ (j:ℝ) ≤ (b.g:ℝ)/4 at h₂
    linarith only [h₂.2,Nat.cast_nonneg (α:=ℝ) b.g]
  have hmComp : (b'.m:ℝ) ≤ b.m := by exact_mod_cast hi.2.2.1
  have hnComp : (b.N:ℝ) ≤ b'.N := by exact_mod_cast hi.2.2.2.1
  have hM : (b.K:ℝ)+j ≤ b.m := by rw [hK,← hK']; exact hM'.trans hmComp
  have hN' : (b'.g:ℝ)-j ≤ b'.N := by rw [hG]; exact hN.trans hnComp
  refine ⟨rank_nonempty_of_bounds b hm hk.1 j (by exact_mod_cast hLower)
    (by exact_mod_cast hM) (by exact_mod_cast hLower') (by exact_mod_cast hN),?_⟩
  have hk' : b'.K ≤ a'.d := by simpa only [hK',hD] using hk.1
  rw [hK,← hK'] at hLower
  rw [← hG] at hLower'
  exact rank_nonempty_of_bounds b' hm' hk' j (by exact_mod_cast hLower)
    (by exact_mod_cast hM') (by exact_mod_cast hLower') (by exact_mod_cast hN')

end Window.Location
