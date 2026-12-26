module

public import ChanPak.Coordinates
public import ChanPak.SystemsBasic
public import ChanPak.Minkowski
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Body

@[expose] public section


/-!
# Euclidean realization of the three regions

Coordinate reindexing preserves Minkowski sums, dilations and Lebesgue volume.
-/
noncomputable section
open Set MeasureTheory
open scoped Pointwise Classical
namespace ChanPak
variable {P Q : Marked} {n : ℕ}

def coords (e : Fin n ≃ Idx P Q) : E n ≃L[ℝ] (Idx P Q → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).trans
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toContinuousLinearEquiv

private theorem body_preimage (e : Fin n ≃ Idx P Q) (p q d : ℝ) :
    body e p q d = coords e ⁻¹' region P Q p q d := rfl

theorem body_sum (e : Fin n ≃ Idx P Q) {p q d r s t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    body e p q d + body e r s t = body e (p+r) (q+s) (d+t) := by
  rw [body_preimage, body_preimage, body_preimage, ← region_sum P Q hp hq hd hr hs ht]
  exact (Set.preimage_add (coords e) (coords e).injective
    (fun a _ => (coords e).surjective a) (fun b _ => (coords e).surjective b)).symm

theorem body_smul (e : Fin n ≃ Idx P Q) (p q d : ℝ) {a : ℝ} (ha : 0 < a) :
    a • body e p q d = body e (a*p) (a*q) (a*d) := by
  rw [body_preimage, body_preimage, ← region_smul P Q p q d ha]
  ext f
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', mem_preimage, mem_preimage,
    mem_smul_set_iff_inv_smul_mem₀ ha.ne', map_smul]

private theorem preserving_coords (e : Fin n ≃ Idx P Q) :
    MeasurePreserving (coords e) volume volume := by
  have eq : ⇑(coords e) = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ∘
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm := by
    funext f i
    obtain ⟨j, rfl⟩ := e.surjective i
    change f (e.symm (e j)) = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm f) (e j)
    rw [e.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [eq]
  exact (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))

theorem body_volume (e : Fin n ≃ Idx P Q) {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) : volume.real (body e p q d) = volume.real (region P Q p q d) := by
  rw [body_preimage]
  exact congrArg ENNReal.toReal ((preserving_coords e).measure_preimage
    (region_properties P Q hp hq hd).2.1.measurableSet.nullMeasurableSet)

def cb (e : Fin n ≃ Idx P Q) (p q d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    ConvexBody (E n) where
  carrier := body e p q d
  convex' := (region_properties P Q hp hq hd).2.2.linear_preimage (coords e).toLinearEquiv.toLinearMap
  isCompact' := (coords e).toHomeomorph.isCompact_preimage.mpr
    (region_properties P Q hp hq hd).2.1
  nonempty' := ⟨0, (region_properties P Q hp hq hd).1⟩

@[simp] theorem coe_cb (e : Fin n ≃ Idx P Q) (p q d : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    (cb e p q d hp hq hd : Set (E n)) = body e p q d := rfl

end ChanPak
