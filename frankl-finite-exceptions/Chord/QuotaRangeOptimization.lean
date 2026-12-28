module

public import Chord.QuotaPolytopeOptimization
public import Chord.FractionalVertexRank

@[expose] public section

open Set

namespace Chord

noncomputable def quotaDeficitLinear {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ℝ) :
    ((ι → ℝ) × ℝ) →L[ℝ] ℝ :=
  (∑ i, p i • ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) - c • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ

@[simp] theorem quotaDeficitLinear_apply {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ℝ)
    (w : ι → ℝ) (b : ℝ) :
    quotaDeficitLinear p c (w,b) = (∑ i, p i*w i)-c*b := by
  simp [quotaDeficitLinear,smul_eq_mul]

theorem quota_maximizer_has_tight_set {ι : Type*} [Fintype ι] (accepted : Finset (Finset ι))
    (hA : accepted.Nonempty) {p : ι → ℝ} {c : ℝ} (hc : 0 < c)
    {w : ι → ℝ} {b : ℝ} (hwb : (w,b) ∈ quotaPolytope accepted)
    (hmax : ∀ x ∈ quotaPolytope accepted,
      quotaDeficitLinear p c x ≤ quotaDeficitLinear p c (w,b)) :
    ∃ A ∈ accepted, (∑ i ∈ A, w i) = b := by
  classical
  let values := accepted.image (fun A => ∑ i ∈ A, w i)
  have hn : values.Nonempty := hA.image _
  let z := values.max' hn
  have hzm : z ∈ values := values.max'_mem hn
  obtain ⟨A,hA,hz⟩ := Finset.mem_image.mp hzm
  have hz₀ : 0 ≤ z := by
    rw [← hz]
    exact Finset.sum_nonneg (fun i _ => (hwb.1 i).1)
  have hzb : z ≤ b := hz ▸ hwb.2.2 A hA
  have hzq : (w,z) ∈ quotaPolytope accepted := by
    refine ⟨fun i => hwb.1 i, ⟨hz₀,hzb.trans hwb.2.1.2⟩, fun B hB => ?_⟩
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨B,hB,rfl⟩
  have hm := hmax (w,z) hzq
  rw [quotaDeficitLinear_apply,quotaDeficitLinear_apply] at hm
  have hz' : b ≤ z := (mul_le_mul_iff_of_pos_left hc).mp (by linarith only [hm])
  exact ⟨A,hA,hz.trans (le_antisymm hzb hz')⟩

end Chord
