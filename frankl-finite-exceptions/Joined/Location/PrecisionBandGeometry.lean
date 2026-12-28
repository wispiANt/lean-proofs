module

public import Joined.Location.LocationAuxiliaryMean

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- The central band stays inside both part slices, with their sampling
fractions O(1/r) and their relative mesh errors O(lambda/K). -/
theorem location_precision_band_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      let a := s.params i
      let a' := auxiliaryParameters a (h i)
      let b := Split.pure a (K i)
      let b' := Split.pure a' (K i)
      b'.m ≤ b.m ∧ b.N ≤ b'.N ∧ 0 < b'.m ∧ 0 < b.N ∧
      ((b.m-b'.m:ℕ):ℝ)/b'.m+((b'.N-b.N:ℕ):ℝ)/b.N ≤ D*a.lam/(K i:ℝ) ∧
      ∀ j : ℤ, |j| ≤ locationBandRadius (K i) →
        ∃ k l : ℕ, (k:ℤ) = (K i:ℤ)+j ∧ (l:ℤ) = (b.g:ℤ)-j ∧ k+l = a.d ∧
          0 < k ∧ k < b'.m ∧ 0 < l ∧ l < b.N ∧
          (k:ℝ)/b'.m ≤ 4/(a.r:ℝ) ∧ (l:ℝ)/b'.N ≤ 4/(a.r:ℝ) := by
  obtain ⟨D,hD,hGeo⟩ := central_likelihood_geometry hs hCase hLoc (hh.mono fun _ h => h.1)
  obtain ⟨_,_,_,_,hComp⟩ := location_rank_comparison hs hCase hLoc
  refine ⟨D,hD,?_⟩
  filter_upwards [hGeo,hComp,(location_band_scale hs hCase hLoc).1,hh,hLoc.1,
    (location_rank_tendsto hs hCase hLoc).eventually_ge_atTop 12,
    hs.2.1.eventually_ge_atTop 8] with i hGeo hComp hBand hh hPure hK hr
  intro a a' b b'
  let m₁ := (a.r:ℝ)*b.K/4
  let m₂ := (a.r:ℝ)*b.g/4
  have hK' : (12:ℝ) ≤ K i := by exact_mod_cast hK
  have hG : (K i:ℝ)/3 ≤ b.g := hComp.2.2.1
  have hG' : (4:ℝ) ≤ b.g := by linarith only [hG,hK']
  have hr' : (8:ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < a.r := by linarith only [hr']
  have hm₁ : 0 < m₁ := hGeo.1
  have hm₂ : 0 < m₂ := hGeo.2.1
  have hm₁' : 1 < m₁ := by
    unfold m₁
    have h := mul_le_mul hr' hK' (by norm_num : (0:ℝ) ≤ 12) hr₀.le
    change (8:ℝ)*12 ≤ (a.r:ℝ)*b.K at h
    linarith only [h]
  have hm₂' : 1 < m₂ := by
    unfold m₂
    have h := mul_le_mul hr' hG' (by norm_num : (0:ℝ) ≤ 4) hr₀.le
    linarith only [h]
  have hM : b'.m ≤ b.m := hGeo.2.2.1
  have hN : b.N ≤ b'.N := hGeo.2.2.2.1
  have hGeo' : ∀ j : ℤ, |j| ≤ locationBandRadius (K i) →
      m₁ ≤ (b'.m:ℝ)-b'.K-j ∧ m₂ ≤ (b.N:ℝ)-b.g+j+1 := by
    intro j hj
    have hj' : |(j:ℝ)| ≤ (locationBandRadius (K i):ℝ) := by exact_mod_cast hj
    exact hGeo.2.2.2.2.2 j (hj'.trans (hBand.2.trans
      (le_min (by linarith only [hK']) (by linarith only [hG]))))
  have hBase := hGeo' 0 (by simp)
  simp only [Int.cast_zero,add_zero,sub_zero] at hBase
  have hM₁ : m₁ ≤ b'.m := by
    have h : 0 ≤ (b'.K:ℝ) := Nat.cast_nonneg _
    linarith only [h,hBase.1]
  have hN₁ : m₂ ≤ b.N := by linarith only [hBase.2,hG']
  have hm' : 0 < b'.m := by exact_mod_cast (hm₁.trans_le hM₁)
  have hn : 0 < b.N := by exact_mod_cast (hm₂.trans_le hN₁)
  refine ⟨hM,hN,hm',hn,?_,?_⟩
  · rw [Nat.cast_sub hM,Nat.cast_sub hN]
    have hM' : (b'.m:ℝ) ≤ b.m := by exact_mod_cast hM
    have hN' : (b.N:ℝ) ≤ b'.N := by exact_mod_cast hN
    exact (add_le_add (div_le_div_of_nonneg_left (sub_nonneg.mpr hM') hm₁ hM₁)
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hN') hm₂ hN₁)).trans hGeo.2.2.2.2.1
  · intro j hj
    have hj' : |(j:ℝ)| ≤ (locationBandRadius (K i):ℝ) := by exact_mod_cast hj
    have hjK := abs_le.mp (hj'.trans hBand.2)
    let k := ((K i:ℤ)+j).toNat
    let l := ((b.g:ℤ)-j).toNat
    have hk₀ : 0 < (K i:ℤ)+j := by
      exact_mod_cast (show 0 < (K i:ℝ)+j by linarith only [hjK.1,hK'])
    have hl₀ : 0 < (b.g:ℤ)-j := by
      exact_mod_cast (show 0 < (b.g:ℝ)-j by linarith only [hjK.2,hG,hK'])
    have hk : (k:ℤ) = (K i:ℤ)+j := Int.toNat_of_nonneg hk₀.le
    have hl : (l:ℤ) = (b.g:ℤ)-j := Int.toNat_of_nonneg hl₀.le
    have hk' : (k:ℝ) = (K i:ℝ)+j := by exact_mod_cast hk
    have hl' : (l:ℝ) = (b.g:ℝ)-j := by exact_mod_cast hl
    have hD : k+l = a.d := by
      have h := Nat.sub_add_cancel hPure.1
      change b.g+K i = a.d at h
      omega
    have hCap := hGeo' j hj
    have hkM : k < b'.m := by
      have he : b'.K = K i := rfl
      rw [he] at hCap
      exact_mod_cast (show (k:ℝ) < b'.m by linarith only [hCap.1,hk',hm₁])
    have hlN : l < b.N := by
      exact_mod_cast (show (l:ℝ) < b.N by linarith only [hCap.2,hl',hm₂'])
    have hMp : (0:ℝ) < b'.m := by exact_mod_cast hm'
    have hNp : (0:ℝ) < b'.N := by exact_mod_cast hn.trans_le hN
    have hMWidth : (a.r:ℝ)*(K i:ℝ) ≤ b'.m := by
      change (a.r:ℝ)*(K i:ℝ) ≤ (width a' (K i):ℕ)
      exact_mod_cast (show a.r*K i ≤ width a' (K i) from Nat.le_add_left _ _)
    have hNWidth : (a.r:ℝ)*(b.g:ℝ) ≤ 2*(b'.N:ℝ) := by
      have hEq : (b'.N:ℝ) = (a.r:ℝ)*b.g-((a.t-h i:ℕ):ℝ) := by
        have hWidth : b'.m+b'.N = a'.n := Nat.add_sub_of_le (show b'.m ≤ a'.n from hM.trans (hPure.2.le.trans (by
          change a.n ≤ a.r*a.d
          exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1)))
        have hSum : (b'.m:ℝ)+(b'.N:ℝ) = (a.r:ℝ)*a.d := by
          have he := congrArg (fun n : ℕ => (n:ℝ)) hWidth
          simpa only [a',auxiliaryParameters,Nat.cast_add,Nat.cast_mul] using he
        have hGg : (b.g:ℝ) = (a.d:ℝ)-K i := Nat.cast_sub hPure.1
        have hbM : (b'.m:ℝ) = ((a.t-h i:ℕ):ℝ)+(a.r:ℝ)*K i := by
          change (width a' (K i):ℝ) = _
          simp only [width,a',auxiliaryParameters,Nat.cast_add,Nat.cast_mul]
        rw [hGg]
        rw [hbM] at hSum
        nlinarith only [hSum]
      have hE : ((a.t-h i:ℕ):ℝ) ≤ 2*(a.r:ℝ) := (div_le_iff₀ hr₀).1 hh.2
      rw [hEq]
      nlinarith only [hE,mul_le_mul_of_nonneg_left hG' hr₀.le]
    refine ⟨k,l,hk,hl,hD,by omega,hkM,by omega,hlN,?_,?_⟩
    · apply (div_le_div_iff₀ hMp hr₀).2
      have hki : (k:ℝ) ≤ 2*(K i:ℝ) := by linarith only [hk',hjK.2,hK']
      nlinarith only [mul_le_mul_of_nonneg_right hki hr₀.le,hMWidth]
    · apply (div_le_div_iff₀ hNp hr₀).2
      have hli : (l:ℝ) ≤ 2*(b.g:ℝ) := by linarith only [hl',hjK.1,hG,hG']
      nlinarith only [mul_le_mul_of_nonneg_right hli hr₀.le,hNWidth]

end Window.Location
