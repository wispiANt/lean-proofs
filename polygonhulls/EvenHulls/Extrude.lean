module

public import EvenHulls.Width
public import EvenHulls.CutsArea

@[expose] public section
noncomputable section
namespace EvenHulls
open Set MeasureTheory Measure
open scoped Pointwise

local instance : IsAddHaarMeasure (volume : Measure Point) := by
  rw [volume_eq_prod]
  infer_instance

def frame (e : Point) : Point →ₗ[ℝ] Point :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![-e.2,e.1; e.1,e.2]

theorem frame_apply (e x : Point) : frame e x = (det e x,dot e x) := by
  ext <;> simp [frame,Matrix.toLin_finTwoProd_apply,det,dot]; ring

theorem frame_area (e : Point) (K : Set Point) :
    volume.real (frame e '' K) = dot e e * volume.real K := by
  have hd : (frame e).det = -dot e e := by
    rw [frame,LinearMap.det_toLin,Matrix.det_fin_two]
    simp [dot]
    ring
  have h : 0 ≤ dot e e := by simp only [dot,← sq]; positivity
  rw [measureReal_def,Measure.addHaar_image_linearMap,hd,abs_neg,abs_of_nonneg h,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal h,measureReal_def]

theorem frame_segment (e : Point) (h : 0 < dot e e) (K : Set Point) :
    frame e '' (K + segment ℝ 0 e) = extendUp (frame e '' K) (dot e e) := by
  rw [image_add]
  have he : frame e e = (0,dot e e) := by rw [frame_apply]; simp [det,mul_comm]
  ext y
  constructor
  · rintro ⟨x,hx,_,⟨_,⟨a,b,ha,hb,hab,rfl⟩,rfl⟩,rfl⟩
    refine ⟨(x,b*dot e e),⟨hx,mul_nonneg hb h.le,mul_le_of_le_one_left h.le (by linarith)⟩,?_⟩
    ext <;> simp [he]
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    change t ∈ Icc 0 (dot e e) at ht
    let b := t / dot e e
    have hb : b ≤ 1 := (div_le_one h).mpr ht.2
    refine ⟨x,hx,_,⟨_,⟨1-b,b,by linarith,div_nonneg ht.1 h.le,by ring,rfl⟩,rfl⟩,?_⟩
    ext <;> simp [he,b,div_mul_cancel₀ _ h.ne']

theorem area_segment {K : Set Point} (hk : IsCompact K) (hc : Convex ℝ K) (e : Point) :
    volume.real (K + segment ℝ 0 e) =
      volume.real K + volume.real ((fun x => det e x) '' K) := by
  by_cases h : e = 0
  · subst e
    have hs : (fun x : Point => det 0 x) '' K ⊆ {0} := by
      rintro _ ⟨x,_,rfl⟩
      simp [det]
    rw [segment_same]
    have hz := measure_mono_null hs (measure_singleton (μ := volume) 0)
    simp [Measure.real,hz]
  have he : 0 < dot e e := by
    have hn : e.1 ≠ 0 ∨ e.2 ≠ 0 := by
      by_contra! hh
      exact h (Prod.ext hh.1 hh.2)
    simp only [dot,← sq]
    rcases hn with h₁|h₂ <;> positivity
  apply mul_left_cancel₀ he.ne'
  rw [← frame_area,frame_segment e he,area_extendUp (hk.image
    (frame e).continuous_of_finiteDimensional) (hc.linear_image _) he.le,frame_area,
    image_image,mul_add]
  simp only [frame_apply]

theorem length_projection_add {K P : Set Point}
    (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hp : IsCompact P) (hq : Convex ℝ P) (ho : P.Nonempty) (e : Point) :
    volume.real ((fun x => det e x) '' (K + P)) =
    volume.real ((fun x => det e x) '' K) + volume.real ((fun x => det e x) '' P) := by
  let L : Point →ₗ[ℝ] ℝ := e.1 • LinearMap.snd ℝ ℝ ℝ - e.2 • LinearMap.fst ℝ ℝ ℝ
  have aux (S : Set Point) (hs : IsCompact S) (ht : Convex ℝ S) (hu : S.Nonempty) :
      ∃ a b, a ≤ b ∧ L '' S = Icc a b := by
    have h := eq_Icc_of_connected_compact ((ht.linear_image L).isConnected (hu.image L))
      (hs.image L.continuous_of_finiteDimensional)
    exact ⟨_,_,nonempty_Icc.mp (h ▸ hu.image L),h⟩
  obtain ⟨a,b,hab,ha⟩ := aux K hk hc hn
  obtain ⟨c,d,hcd,hb⟩ := aux P hp hq ho
  change volume.real (L '' (K + P)) = volume.real (L '' K) + volume.real (L '' P)
  rw [image_add,ha,hb,Icc_add_Icc hab hcd]
  simp only [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),
    max_eq_left (sub_nonneg.mpr hcd),max_eq_left (sub_nonneg.mpr (add_le_add hab hcd))]
  ring

theorem compact_seg (e : Point) : IsCompact (segment ℝ 0 e) := by
  rw [← convexHull_pair]
  exact (finite_singleton e |>.insert 0).isCompact_convexHull ℝ

theorem area_generators {K : Set Point} (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (p : Point) (v : ℕ → Point) (n : ℕ) :
    let P := {p} + ∑ i ∈ Finset.range n, segment ℝ (0 : Point) (v i)
    IsCompact P ∧ Convex ℝ P ∧ P.Nonempty ∧
      volume.real (K + P) = volume.real K + volume.real P +
        ∑ i ∈ Finset.range n, volume.real ((fun x => det (v i) x) '' K) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    refine ⟨isCompact_singleton,convex_singleton _,singleton_nonempty _,?_⟩
    rw [add_comm K,singleton_add,image_add_left,measureReal_def,measure_preimage_add]
    simp [Measure.real]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ,← add_assoc]
    obtain ⟨hp,hq,ho,he⟩ := ih
    have hseg := compact_seg (v n)
    refine ⟨hp.add hseg,hq.add (convex_segment ..),ho.add ⟨0,left_mem_segment ..⟩,?_⟩
    rw [← add_assoc K,area_segment (hk.add hp) (hc.add hq),area_segment hp hq,
      length_projection_add hk hc hn hp hq ho,he,Finset.sum_range_succ]
    ring

end EvenHulls
