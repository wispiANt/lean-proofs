module

public import Chord.StarPersistenceSlope
public import Chord.Perturbation

@[expose] public section

/-! A positive right derivative at every active rank gives a strict
local increase of the excess over the entire finite star envelope. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

noncomputable def quotaStar (d i : ℕ) (δ : ℝ) : ℝ :=
  (Finset.range (i+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos i)⟩
    fun k => binCDF d k (((k : ℝ)+δ)/(d : ℝ))

theorem le_quotaStar {d i k : ℕ} (hk : k ≤ i) (δ : ℝ) :
    binCDF d k (((k : ℝ)+δ)/(d : ℝ)) ≤ quotaStar d i δ := by
  unfold quotaStar
  exact Finset.le_sup' (fun j : ℕ => binCDF d j (((j : ℝ)+δ)/(d : ℝ)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem exists_quotaStar_rank (d i : ℕ) (δ : ℝ) :
    ∃ k ≤ i, quotaStar d i δ = binCDF d k (((k : ℝ)+δ)/(d : ℝ)) := by
  unfold quotaStar
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (i+1))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos i)⟩
    (fun k => binCDF d k (((k : ℝ)+δ)/(d : ℝ)))
  exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),he⟩

theorem iid_star_eventually_persists_right {n i : ℕ} (hi : i ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {b m L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hib : (i : ℝ) ≤ b) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hδ : (n+1 : ℕ)*m-b ≤ 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hp : quotaStar (n+1) i ((n+1 : ℕ)*m-b) ≤ iidLowerTail (n+1) μ b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂ν) = m+t/(n+1 : ℕ) ∧
      iidLowerTail (n+1) μ b-quotaStar (n+1) i ((n+1 : ℕ)*m-b) <
        iidLowerTail (n+1) ν b-quotaStar (n+1) i ((n+1 : ℕ)*m-b+t) := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let S := quotaStar d i δ
  let p := iidLowerTail d μ b
  let B (k : ℕ) (t : ℝ) := binCDF d k (((k : ℝ)+δ+t)/(d : ℝ))
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hB0 (k : ℕ) : B k 0 = binCDF d k (((k : ℝ)+δ)/(d : ℝ)) := by simp [B]
  obtain ⟨_,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hnon : ¬ ∀ᵐ y ∂μ, y = m := by
    intro hh
    have h' := integral_congr_ae (hh.mono fun y hy => congrArg (fun x : ℝ => (x-m)^2) hy)
    rw [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero] at h'
    exact hv.ne' h'
  obtain ⟨aLow,haLow,aHigh,haHigh,F,G,hF,hG,hDF,hDG,hpert⟩ :=
    iid_two_sided_mean_perturbation μ hμ hm hnon hcontact
  have hAll (k : Fin (i+1)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), p-S < G t-B k t := by
    have hk : k.val ≤ i := Nat.le_of_lt_succ k.isLt
    have hkn := hk.trans hi
    let z := ((k.val : ℝ)+δ)/(d : ℝ)
    have hBB : HasDerivAt (B k) (-binomialSlope n k z) 0 := by
      let r (t : ℝ) := ((k.val : ℝ)+δ+t)/(d : ℝ)
      have hr : HasDerivAt r (1/(d : ℝ)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add ((k.val : ℝ)+δ)).div_const (d : ℝ))
      have hz : r 0 = z := by simp [r,z]
      have hC : HasDerivAt (binCDF d k.val) (-(d : ℝ)*binomialSlope n k.val z) (r 0) := by
        rw [hz]
        exact binCDF_hasDerivAt hkn z
      have h := hC.comp 0 hr
      change HasDerivAt (B k) (-(d : ℝ)*binomialSlope n k z*(1/(d : ℝ))) 0 at h
      rwa [show -(d : ℝ)*binomialSlope n k z*(1/(d : ℝ)) = -binomialSlope n k z by
        field_simp [hd.ne']] at h
    have hBS : B k 0 ≤ S := (hB0 k).trans_le (le_quotaStar hk δ)
    rcases hBS.eq_or_lt with he | hlt
    · have hq₀ : binCDF d 0 (m-b/(d : ℝ)) ≤ S := by
        rw [show m-b/(d : ℝ) = δ/(d : ℝ) by
          dsimp [δ]; rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
        simpa only [Nat.cast_zero, zero_add] using le_quotaStar (d := d) (Nat.zero_le i) δ
      have hs : L < binomialSlope n k z :=
        iid_star_active_rank_slope_lt hkn μ hμ hm hm₀ hm₁
          ((Nat.cast_le.mpr hk).trans hib) hb hp₀ hp₁ hδ hcontact hnBern
          (hq₀.trans_eq (he.symm.trans (hB0 k))) ((hB0 k).symm.trans_le (he.trans_le hp))
      let E (t : ℝ) := G t-B k t
      have hE : HasDerivAt E (-L-(-binomialSlope n k z)) 0 := hDG.sub hBB
      have hpos : 0 < -L-(-binomialSlope n k z) := by linarith only [hs]
      have htrend := hE.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
      filter_upwards [htrend.eventually (Ioi_mem_nhds hpos),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht₀
      have ht' : 0 < slope E 0 t := ht
      have heg : E 0 = p-S := by unfold E p; rw [hG,he]
      rw [← heg]
      exact (slope_pos_iff_of_le (show (0 : ℝ) < t from ht₀).le).mp ht'
    · have hlt' : p-S < G 0-B k 0 := by rw [hG]; exact sub_lt_sub_left hlt p
      have hcont := (hDG.continuousAt.sub hBB.continuousAt)
      exact (hcont.tendsto.eventually (Ioi_mem_nhds hlt')).filter_mono nhdsWithin_le_nhds
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 aHigh := Ioo_mem_nhdsGT haHigh
  filter_upwards [(Filter.eventually_all.2 hAll), hnear] with t ht ht₀
  obtain ⟨ν,hν,hνS,hνm,hνP⟩ := hpert t ⟨haLow.le.trans ht₀.1.le,ht₀.2.le⟩
  rw [ite_eq_right ht₀.1.not_ge] at hνP
  obtain ⟨k,hk,hS⟩ := exists_quotaStar_rank d i (δ+t)
  refine ⟨ν,hν,hνS,hνm,?_⟩
  change p-S < iidLowerTail d ν b-quotaStar d i (δ+t)
  rw [← hνP,hS]
  have H := ht ⟨k,Nat.lt_succ_of_le hk⟩
  simpa only [B,add_assoc] using H

end Chord
