module

public import ChanPak.Interfaces
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-!
Splitting the shared coordinate at the endpoint of its first interval gives two
products. These lemmas compute their measures using a coordinate permutation
and a translation, so that neither contributes a determinant factor.
-/
open Set MeasureTheory
open scoped Classical Pointwise
noncomputable section

namespace ChanPak.Fibers

variable {I J X : Type} [PartialOrder I] [PartialOrder J]

def block (I : Type) [PartialOrder I] (p : ℝ) : Set (I → ℝ) :=
  {f | (∀ i, f i ∈ Icc 0 p) ∧ Monotone f}

theorem block_eq (p : ℝ) :
    block I p = Icc 0 (fun _ => p) ∩ {f : I → ℝ | Monotone f} := by
  ext f
  simp only [block, mem_inter_iff, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.zero_apply,
    forall_and]

variable [Fintype I] [Fintype J] [Fintype X]

theorem block_measurable (p : ℝ) : MeasurableSet (block I p) := by
  rw [block_eq]
  exact (isClosed_Icc.inter isClosed_monotone).measurableSet

theorem block_finite (p : ℝ) : volume (block I p) ≠ ⊤ := by
  rw [block_eq]
  exact measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_lt_top.ne

omit [Fintype I] in
theorem block_smul {p : ℝ} (hp : 0 < p) : block I p = p • block I 1 := by
  ext f
  constructor
  · rintro ⟨hf, hm⟩
    refine ⟨fun i => f i / p, ⟨fun i => ?_, fun i j hij => div_le_div_of_nonneg_right
      (hm hij) hp.le⟩, ?_⟩
    · exact ⟨div_nonneg (hf i).1 hp.le, (div_le_one hp).mpr (hf i).2⟩
    · funext i
      exact mul_div_cancel₀ _ hp.ne'
  · rintro ⟨g, ⟨hg, hm⟩, rfl⟩
    refine ⟨fun i => ?_, fun i j hij => mul_le_mul_of_nonneg_left (hm hij) hp.le⟩
    exact ⟨mul_nonneg hp.le (hg i).1, (mul_le_mul_of_nonneg_left (hg i).2 hp.le).trans_eq
      (mul_one p)⟩

theorem block_scale {p : ℝ} (hp : 0 < p) :
    volume.real (block I p) = p ^ Fintype.card I * volume.real (block I 1) := by
  rw [block_smul hp, measureReal_def, Measure.addHaar_smul_of_nonneg _ hp.le,
      Module.finrank_fintype_fun_eq_card, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (pow_nonneg hp.le _), measureReal_def]

abbrev Axes (I J : Type) := (I ⊕ J) ⊕ Unit

def unpack (e : Axes I J ≃ X) (h : X → ℝ) (f : X → ℝ) :
    ((I → ℝ) × (J → ℝ)) × ℝ :=
  (((fun i => (f - h) (e (.inl (.inl i)))), (fun j => (f - h) (e (.inl (.inr j))))),
    (f - h) (e (.inr ())))

omit [PartialOrder I] [PartialOrder J] in
theorem unpack_preserves (e : Axes I J ≃ X) (h : X → ℝ) :
    MeasurePreserving (unpack e h) volume volume := by
  have h₀ := (volume_measurePreserving_piCongrLeft (fun _ : X => ℝ) e).symm _
  have h₁ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Axes I J => ℝ)
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)
  have h₃ := volume_preserving_piUnique (fun _ : Unit => ℝ)
  exact (h₂.prod h₃).comp (h₁.comp (h₀.comp (measurePreserving_sub_right volume h)))

def slab (e : Axes I J ≃ X) (h : X → ℝ) (p q d : ℝ) : Set (X → ℝ) :=
  unpack e h ⁻¹' ((block I p ×ˢ block J q) ×ˢ Icc 0 d)

theorem slab_measurable (e : Axes I J ≃ X) (h : X → ℝ) (p q d : ℝ) :
    MeasurableSet (slab e h p q d) :=
  (((block_measurable p).prod (block_measurable q)).prod measurableSet_Icc).preimage
    (unpack_preserves e h).measurable

theorem slab_volume (e : Axes I J ≃ X) (h : X → ℝ) (p q d : ℝ) :
    volume (slab e h p q d) =
      (volume (block I p) * volume (block J q)) * ENNReal.ofReal d := by
  rw [slab, (unpack_preserves e h).measure_preimage
       (((block_measurable p).prod (block_measurable q)).prod measurableSet_Icc).nullMeasurableSet,
       Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod (I → ℝ) (J → ℝ),
       Measure.prod_prod, Real.volume_Icc, sub_zero]

theorem slab_finite (e : Axes I J ≃ X) (h : X → ℝ) (p q d : ℝ) :
    volume (slab e h p q d) ≠ ⊤ := by
  rw [slab_volume]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (block_finite p) (block_finite q))
    ENNReal.ofReal_ne_top

theorem slab_real (e : Axes I J ≃ X) (h : X → ℝ) {p q d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 ≤ d) :
    volume.real (slab e h p q d) =
      (p ^ Fintype.card I * volume.real (block I 1)) *
      (q ^ Fintype.card J * volume.real (block J 1)) * d := by
  rw [← block_scale hp, ← block_scale hq, measureReal_def, slab_volume, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hd]
  rfl

end ChanPak.Fibers
