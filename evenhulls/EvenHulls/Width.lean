module

public import EvenHulls.Common
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
namespace EvenHulls
open MeasureTheory Set
open scoped ENNReal

/-- Minkowski addition by the segment from (0,0) to (0,t). -/
def extendUp (K : Set Point) (t : ℝ) : Set Point :=
  (fun z : Point × ℝ => (z.1.1, z.1.2 + z.2)) '' (K ×ˢ Icc 0 t)

theorem compact_extendUp {K : Set Point} (h : IsCompact K) (t : ℝ) :
    IsCompact (extendUp K t) :=
  (h.prod isCompact_Icc).image (by fun_prop)

theorem slice_interval {K : Set Point} (h : IsCompact K) (hc : Convex ℝ K)
    {x : ℝ} (hx : x ∈ Prod.fst '' K) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.mk x ⁻¹' K = Icc a b := by
  have hu : IsCompact (Prod.mk x ⁻¹' K) := by
    have he : Prod.mk x ⁻¹' K = Prod.snd '' (K ∩ Prod.fst ⁻¹' {x}) := by
      ext y
      constructor
      · exact fun hy => ⟨(x,y), ⟨hy,rfl⟩,rfl⟩
      · rintro ⟨⟨u,v⟩, ⟨huv,hu⟩,hv⟩
        change u = x at hu
        change v = y at hv
        subst u v
        exact huv
    rw [he]
    exact (h.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := hx
  have hn : (Prod.mk u ⁻¹' K).Nonempty := ⟨v,huv⟩
  obtain ⟨a, ha⟩ := hu.exists_isLeast hn
  obtain ⟨b, hb⟩ := hu.exists_isGreatest hn
  have hab := ha.2 hb.1
  refine ⟨a,b,hab,Subset.antisymm (fun y hy => ⟨ha.2 hy,hb.2 hy⟩) ?_⟩
  rw [← segment_eq_Icc hab]
  rintro y ⟨s,t,hs,ht,hst,rfl⟩
  have hp := hc (show (u,a) ∈ K from ha.1) (show (u,b) ∈ K from hb.1) hs ht hst
  change (s*u+t*u,s*a+t*b) ∈ K at hp
  rw [← add_mul,hst,one_mul] at hp
  exact hp

theorem slice_extendUp {K : Set Point} {t : ℝ} (ht : 0 ≤ t)
    {x a b : ℝ} (hab : a ≤ b) (hs : Prod.mk x ⁻¹' K = Icc a b) :
    Prod.mk x ⁻¹' extendUp K t = Icc a (b+t) := by
  ext y
  constructor
  · rintro ⟨⟨⟨u,v⟩,z⟩,⟨hv,hz⟩,he⟩
    change (u,v+z) = (x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hv' : v ∈ Icc a b := hs ▸ (show v ∈ Prod.mk u ⁻¹' K from hv)
    exact ⟨hv'.1.trans (le_add_of_nonneg_right hz.1),add_le_add hv'.2 hz.2⟩
  · rintro ⟨ha,hb⟩
    by_cases hy : y ≤ b
    · exact ⟨((x,y),0),⟨show y ∈ Prod.mk x ⁻¹' K by rw [hs]; exact ⟨ha,hy⟩,
        le_rfl,ht⟩,by simp⟩
    · exact ⟨((x,b),y-b),⟨show b ∈ Prod.mk x ⁻¹' K by rw [hs]; exact ⟨hab,le_rfl⟩,
        by linarith,by linarith⟩,by simp⟩

theorem volume_extendUp {K : Set Point} (h : IsCompact K) (hc : Convex ℝ K)
    {t : ℝ} (ht : 0 ≤ t) :
    volume (extendUp K t) = volume K + ENNReal.ofReal t * volume (Prod.fst '' K) := by
  have hf : (fun x : ℝ => volume (Prod.mk x ⁻¹' extendUp K t)) =
      fun x => volume (Prod.mk x ⁻¹' K) +
        (Prod.fst '' K).indicator (fun _ => ENNReal.ofReal t) x := by
    funext x
    by_cases hx : x ∈ Prod.fst '' K
    · obtain ⟨a,b,hab,hs⟩ := slice_interval h hc hx
      rw [indicator_of_mem hx, slice_extendUp ht hab hs, hs, Real.volume_Icc,
        Real.volume_Icc, show b+t-a = b-a+t by ring, ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]
    · have he : Prod.mk x ⁻¹' K = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hx ⟨(x,y),hy,rfl⟩
      have he' : Prod.mk x ⁻¹' extendUp K t = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro y ⟨⟨p,z⟩,⟨hp,_⟩,e⟩
        exact hx ⟨p,hp,congrArg Prod.fst e⟩
      rw [he,he',indicator_of_notMem hx,add_zero]
  rw [Measure.volume_eq_prod, Measure.prod_apply (compact_extendUp h t).measurableSet,
      Measure.prod_apply h.measurableSet, hf, lintegral_add_left
        (measurable_measure_prodMk_left h.measurableSet),
      lintegral_indicator_const (h.image continuous_fst).measurableSet]

theorem area_extendUp {K : Set Point} (h : IsCompact K) (hc : Convex ℝ K)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (extendUp K t) = volume.real K + t * volume.real (Prod.fst '' K) := by
  simp only [Measure.real,volume_extendUp h hc ht,ENNReal.toReal_add h.measure_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.image continuous_fst).measure_lt_top.ne),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal ht]

end EvenHulls
