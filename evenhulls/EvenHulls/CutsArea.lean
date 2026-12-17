module

public import EvenHulls.Common
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Convex.Join

@[expose] public section
noncomputable section
namespace EvenHulls
open MeasureTheory Measure Set
open scoped ENNReal

local instance : IsAddHaarMeasure (volume : Measure Point) := by
  rw [volume_eq_prod]
  infer_instance

def halfSquare : Set Point := {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1}

theorem halfSquare_area : volume.real halfSquare = 1 / 2 := by
  let s := Prod.swap ⁻¹' halfSquare
  let q : Set Point := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hm : MeasurableSet halfSquare :=
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))).measurableSet
  have hs : volume s = volume halfSquare := by
    rw [volume_eq_prod]
    exact measurePreserving_swap.measure_preimage hm.nullMeasurableSet
  have hu : halfSquare ∪ s = q := by
    ext x
    simp only [s, q, halfSquare, mem_union, mem_preimage, mem_ofPred_eq,
      Prod.fst_swap, Prod.snd_swap, mem_prod, mem_Icc]
    rcases le_total x.1 x.2 with h|h <;> constructor
    all_goals first | rintro (⟨a,b,c⟩|⟨a,b,c⟩) <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
                    | rintro ⟨⟨a,b⟩,c,d⟩; first | exact Or.inl ⟨c,h,b⟩ | exact Or.inr ⟨a,h,d⟩
  have hq : volume q = 1 := by
    rw [volume_eq_prod, prod_prod]
    simp [Real.volume_Icc]
  have hz : AEDisjoint volume halfSquare s := by
    let f : Point →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
    have hf : f.ker ≠ ⊤ := by
      intro h
      have h' := LinearMap.ker_eq_top.mp h
      have := LinearMap.congr_fun h' (1,0)
      simp [f] at this
    refine measure_mono_null ?_ (volume.addHaar_submodule f.ker hf)
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (le_antisymm hx.2.2.1 hx.1.2.1))
  have ht : volume halfSquare ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (subset_union_left (s := halfSquare) (t := s)))
    rw [hu, hq]
    exact ENNReal.one_lt_top
  have he := measureReal_union₀ (hm.preimage measurable_swap).nullMeasurableSet hz ht (hs ▸ ht)
  rw [hu, measureReal_def, hq, ENNReal.toReal_one, measureReal_def, measureReal_def, hs] at he
  rw [measureReal_def]
  linarith

def triangleMap (a b c : Point) : Point →ₗ[ℝ] Point :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![b.1 - a.1, c.1 - b.1; b.2 - a.2, c.2 - b.2]

theorem triangle_param (a b c : Point) :
    convexHull ℝ {a,b,c} = (fun z => a + z) '' (triangleMap a b c '' halfSquare) := by
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left,
    image_image]
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨p,q,hp,hq,hpq,rfl⟩, ⟨u,v,hu,hv,huv,rfl⟩⟩
    refine ⟨(v,v*q), ⟨mul_nonneg hv hq, mul_le_of_le_one_right hv (by linarith), by linarith⟩, ?_⟩
    rw [show u = 1-v by linarith, show p = 1-q by linarith]
    ext <;> simp [triangleMap, Matrix.toLin_finTwoProd_apply] <;> ring
  · rintro ⟨⟨s,t⟩, ⟨ht,hts,hs⟩, rfl⟩
    change (0 : ℝ) ≤ t at ht
    change t ≤ s at hts
    change s ≤ 1 at hs
    obtain ⟨r,hr,hr',hrt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ s*r=t := by
      rcases (ht.trans hts).eq_or_lt with h|h
      · exact ⟨0, le_rfl, zero_le_one, by simp; linarith⟩
      · exact ⟨t/s, div_nonneg ht h.le, (div_le_one h).mpr hts, mul_div_cancel₀ t h.ne'⟩
    subst t
    exact ⟨_, ⟨1-r,r,sub_nonneg.mpr hr',hr,by ring,rfl⟩,
      ⟨1-s,s,sub_nonneg.mpr hs,by linarith,by ring,by
        ext <;> simp [triangleMap, Matrix.toLin_finTwoProd_apply] <;> ring⟩⟩

theorem triangle_area (a b c : Point) :
    volume.real (convexHull ℝ {a,b,c}) = |det (b-a) (c-a)| / 2 := by
  have hd : (triangleMap a b c).det = det (b-a) (c-a) := by
    rw [triangleMap, LinearMap.det_toLin, Matrix.det_fin_two]
    simp [det]
    ring
  rw [triangle_param, measureReal_def, image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, halfSquare_area]
  ring

end EvenHulls

