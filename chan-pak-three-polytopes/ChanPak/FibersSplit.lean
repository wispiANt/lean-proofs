module

public import ChanPak.FibersAxes

@[expose] public section


/-! Exact partition at the common coordinate, up to a null hyperplane. -/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace ChanPak.Fibers
variable (P Q : Marked) (p q d : ℝ) (f : Idx P Q → ℝ)

theorem left_unpack :
    unpack (leftAxes P Q) 0 f =
    ((slot P (f w) (fun i => f (u i)) ∘ OrderDual.ofDual, (fun j => f (v j))), f z) := by
  unfold unpack
  rw [sub_zero]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i
  change f (slot P w u (OrderDual.ofDual i)) = slot P (f w) (fun k => f (u k)) (OrderDual.ofDual i)
  by_cases hi : OrderDual.ofDual i = P.mark
  · simp only [hi, slot_mark]
  · simp only [slot, dite_eq_right hi]

theorem right_unpack :
    unpack (rightAxes P Q) (shift P Q p) f =
    (((fun i : Rest P => f (u i)) ∘ OrderDual.ofDual, slot Q (f w - p) (fun j => f (v j))), f z) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    exact sub_zero _
  · funext j
    change (f - shift P Q p) (slot Q w v j) = slot Q (f w - p) (fun k => f (v k)) j
    by_cases hj : j = Q.mark
    · simp only [hj, slot_mark]
      rfl
    · simp only [slot, dite_eq_right hj]
      exact sub_zero _
  · exact sub_zero _

theorem mem_reverse {I : Type} [PartialOrder I] (g : I → ℝ) :
    (g ∘ OrderDual.ofDual) ∈ block Iᵒᵈ p ↔ (∀ i, g i ∈ Icc 0 p) ∧ Antitone g := by
  unfold block
  rw [mem_ofPred_eq, monotone_comp_ofDual_iff]
  rfl

theorem antitone_extend (a : ℝ) (t : Rest P → ℝ) :
    Antitone (slot P a t) ↔ Antitone t ∧ (∀ i : Rest P, P.mark < i.val → t i ≤ a) :=
  mono_extend P (X := ℝᵒᵈ) a t

theorem left_iff (hq : 0 ≤ q) :
    f ∈ slab (leftAxes P Q) 0 p q d ↔ f ∈ region P Q p q d ∧ f w ≤ p := by
  rw [slab, mem_preimage, left_unpack]
  change (((slot P (f w) (fun i => f (u i))) ∘ OrderDual.ofDual ∈ block P.carrierᵒᵈ p ∧
    (fun j => f (v j)) ∈ block (Rest Q) q) ∧ f z ∈ Icc 0 d) ↔ _
  rw [mem_reverse, bound_extend, antitone_extend]
  constructor
  · rintro ⟨⟨⟨⟨hw,hu⟩,hmu,hwu⟩,hv,hmv⟩,hz⟩
    refine ⟨⟨hu,hv,hmu,hmv,⟨hw.1,hw.2.trans (le_add_of_nonneg_right hq)⟩,hwu,?_,hz⟩,hw.2⟩
    intro j _
    exact (sub_le_self _ (hv j).1).trans hw.2
  · rintro ⟨⟨hu,hv,hmu,hmv,hw,hwu,_,hz⟩,hwp⟩
    exact ⟨⟨⟨⟨⟨hw.1,hwp⟩,hu⟩,hmu,hwu⟩,hv,hmv⟩,hz⟩

theorem right_iff (hp : 0 ≤ p) :
    f ∈ slab (rightAxes P Q) (shift P Q p) p q d ↔ f ∈ region P Q p q d ∧ p ≤ f w := by
  rw [slab, mem_preimage, right_unpack]
  change (((fun i : Rest P => f (u i)) ∘ OrderDual.ofDual ∈ block (Rest P)ᵒᵈ p ∧
    slot Q (f w - p) (fun j => f (v j)) ∈ block Q.carrier q) ∧ f z ∈ Icc 0 d) ↔ _
  rw [mem_reverse, block, mem_ofPred_eq, bound_extend, mono_extend]
  constructor
  · rintro ⟨⟨⟨hu,hmu⟩,⟨hw,hv⟩,hmv,hwv⟩,hz⟩
    have hwp := sub_nonneg.mp hw.1
    exact ⟨⟨hu,hv,hmu,hmv,⟨hp.trans hwp,sub_le_iff_le_add'.mp hw.2⟩,
      fun i _ => (hu i).2.trans hwp,fun j hj => sub_le_comm.mp (hwv j hj), hz⟩,hwp⟩
  · rintro ⟨⟨hu,hv,hmu,hmv,hw,_,hwv,hz⟩,hwp⟩
    exact ⟨⟨⟨hu,hmu⟩,⟨⟨sub_nonneg.mpr hwp,sub_le_iff_le_add'.mpr hw.2⟩,hv⟩,
      hmv,fun j hj => sub_le_comm.mp (hwv j hj)⟩,hz⟩

theorem partition (hp : 0 ≤ p) (hq : 0 ≤ q) :
    region P Q p q d =
      slab (leftAxes P Q) 0 p q d ∪ slab (rightAxes P Q) (shift P Q p) p q d := by
  ext g
  rw [mem_union, left_iff P Q p q d g hq, right_iff P Q p q d g hp, ← and_or_left]
  exact (and_iff_left (le_total _ _)).symm

theorem overlap_null (hp : 0 ≤ p) (hq : 0 ≤ q) :
    AEDisjoint volume (slab (leftAxes P Q) 0 p q d)
      (slab (rightAxes P Q) (shift P Q p) p q d) := by
  apply measure_mono_null _ (Measure.pi_eval_preimage_null
    (fun _ : Idx P Q => (volume : Measure ℝ)) (i := w) (measure_singleton p))
  rintro g ⟨hl,hr⟩
  exact le_antisymm ((left_iff P Q p q d g hq).mp hl).2 ((right_iff P Q p q d g hp).mp hr).2

theorem region_real (hp : 0 ≤ p) (hq : 0 ≤ q) :
    volume.real (region P Q p q d) = volume.real (slab (leftAxes P Q) 0 p q d) +
      volume.real (slab (rightAxes P Q) (shift P Q p) p q d) := by
  rw [measureReal_def, partition P Q p q d hp hq,
      measure_union₀ (slab_measurable _ _ _ _ _).nullMeasurableSet (overlap_null P Q p q d hp hq),
      ENNReal.toReal_add (slab_finite _ _ _ _ _) (slab_finite _ _ _ _ _)]
  rfl

end ChanPak.Fibers
