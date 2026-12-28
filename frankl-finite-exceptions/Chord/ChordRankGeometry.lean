module

public import Chord.ChordLevel
public import Chord.RankAdjacent

@[expose] public section

open Set

namespace Chord

theorem binCDF_adjacent_shift_gt {n k : ℕ} (hk : k < n) {δ : ℝ}
    (hδ₀ : 2/3 ≤ δ) (hδ₁ : δ ≤ 1) (hdim : n-k ≤ 2*(k+1) ∨ δ = 2/3) :
    binCDF (n+1) k (((k : ℝ)+δ)/(n+1 : ℕ)) >
      binCDF (n+1) (k+1) ((((k+1 : ℕ) : ℝ)+δ)/(n+1 : ℕ)) := by
  let m := n-k
  have hm : 0 < m := Nat.sub_pos_of_lt hk
  have hdim' : m ≤ 2*(k+1) ∨ 1-δ = 1/3 := hdim.imp id (fun h => by linarith only [h])
  have h := binCDF_adjacent_rank_gt (n := k+1) (m := m) (Nat.succ_pos k) hm
    (q := 1-δ) (sub_nonneg.mpr hδ₁) (by linarith only [hδ₀]) hdim'
  have he : k+1+m = n+1 := by dsimp [m]; omega
  rw [he,Nat.add_sub_cancel] at h
  have he₀ : ((k+1 : ℕ) : ℝ)-(1-δ) = (k : ℝ)+δ := by push_cast; ring
  have he₁ : (k : ℝ)+δ+1 = ((k+1 : ℕ) : ℝ)+δ := by push_cast; ring
  rwa [he₀,he₁] at h

theorem chord_deficit_range_of_slope_ge_one {n k : ℕ} (hk : k < n)
    {f p : ℝ} (hf : f ∈ Ico 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let δ := ((1-f)*u+f*v)-((k : ℝ)+f)
    1 ≤ v-u → 2/3 < δ → δ ≤ 1 →
      2/3 < u-k ∧ u-k ≤ 1 ∧ 3*k+4 ≤ d := by
  intro d u v δ hs hδ₀ hδ₁
  let α := u-k
  let β := v-(k+1 : ℕ)
  have hαβ : α ≤ β := by dsimp [α,β]; push_cast; linarith only [hs]
  have hcomb : δ = (1-f)*α+f*β := by dsimp [δ,α,β]; push_cast; ring
  have hα : α ≤ δ := by
    rw [hcomb]
    nlinarith only [mul_nonneg hf.1 (sub_nonneg.mpr hαβ)]
  have hβ : δ ≤ β := by
    rw [hcomb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hαβ)]
  have hkd : k < d := by dsimp [d]; omega
  have hjd : k+1 < d := by dsimp [d]; omega
  have hu := binQuantile_spec hkd hp
  have hv := binQuantile_spec hjd hp
  change u ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (u/(d : ℝ)) = p at hu
  change v ∈ Ioo 0 (d : ℝ) ∧ binCDF d (k+1) (v/(d : ℝ)) = p at hv
  have hα₀ : 2/3 < α := by
    by_contra! hh
    let z₀ := (k : ℝ)+2/3
    let z₁ := ((k+1 : ℕ) : ℝ)+2/3
    have hz₀ : u ≤ z₀ := by dsimp [α] at hh; dsimp [z₀]; linarith only [hh]
    have hz₁ : z₁ < v := by
      have h := hδ₀.trans_le hβ
      dsimp [β] at h
      dsimp [z₁]
      linarith only [h]
    have hR₀ : z₀ ∈ Icc 0 (d : ℝ) := by
      refine ⟨by dsimp [z₀]; positivity,?_⟩
      have h : ((k+1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hjd.le
      dsimp [z₀]; push_cast at h
      linarith only [h]
    have hR₁ : z₁ ∈ Icc 0 (d : ℝ) := ⟨by dsimp [z₁]; positivity,hz₁.le.trans hv.1.2.le⟩
    have h₀ := (binCDF_total_strictAntiOn hkd).antitoneOn (Ioo_subset_Icc_self hu.1) hR₀ hz₀
    have h₁ := binCDF_total_strictAntiOn hjd hR₁ (Ioo_subset_Icc_self hv.1) hz₁
    change binCDF d (k+1) (v/(d : ℝ)) < binCDF d (k+1) (z₁/(d : ℝ)) at h₁
    rw [hu.2] at h₀
    rw [hv.2] at h₁
    have h := binCDF_adjacent_shift_gt hk (δ := (2/3 : ℝ)) le_rfl (by norm_num) (Or.inr rfl)
    exact h.not_ge (h₀.trans h₁.le)
  have hα₁ : α ≤ 1 := hα.trans hδ₁
  refine ⟨hα₀,hα₁,?_⟩
  by_contra! hdim
  have hdim' : n-k ≤ 2*(k+1) := by dsimp [d] at hdim; omega
  have hle : ((k+1 : ℕ) : ℝ)+α ≤ v := by dsimp [β] at hαβ; linarith only [hαβ]
  have hR : ((k+1 : ℕ) : ℝ)+α ∈ Icc 0 (d : ℝ) :=
    ⟨add_nonneg (Nat.cast_nonneg _) (by linarith only [hα₀]),hle.trans hv.1.2.le⟩
  have h₁ := (binCDF_total_strictAntiOn hjd).antitoneOn hR (Ioo_subset_Icc_self hv.1) hle
  rw [hv.2] at h₁
  have h := binCDF_adjacent_shift_gt hk hα₀.le hα₁ (Or.inl hdim')
  rw [show (k : ℝ)+α = u by dsimp [α]; ring,hu.2] at h
  exact h.not_ge h₁

end Chord
