module

public import ChanPak.Lift

@[expose] public section


/-! An explicit transport of the finite TU certificate, distinction and dimensions
to precisely the Euclidean space on which the mixed volume is evaluated. -/
noncomputable section
open Set
open scoped Classical
namespace ChanPak

def Certified {n : ℕ} (S : Set (E n)) : Prop :=
  ∃ (r : ℕ) (M : Matrix (Fin r) (Fin n) ℤ) (b : Fin r → Fin 4),
    M.IsTotallyUnimodular ∧ S = {f | ∀ i, ∑ j, (M i j : ℝ) * f j ≤ (b i).val}

variable {P Q : Marked} {n : ℕ} (e : Fin n ≃ Idx P Q)

theorem body_certified {p q d : ℝ} (h : IsTURegion (region P Q p q d)) :
    Certified (body e p q d) := by
  obtain ⟨r,M,b,hM,hs⟩ := h
  refine ⟨r, M.submatrix id e, b, hM.submatrix id e, ?_⟩
  ext f
  simp only [body, hs, mem_ofPred_eq, Matrix.submatrix_apply, id_eq]
  apply forall_congr'
  intro i
  rw [← Equiv.sum_comp e (fun j => (M i j : ℝ) * f (e.symm j))]
  simp

private def axes : E n ≃ₗ[ℝ] (Idx P Q → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ e.symm)

theorem body_rank (p q d : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (body e p q d)) =
    Module.finrank ℝ (Submodule.span ℝ (region P Q p q d)) := by
  have he : axes e '' body e p q d = region P Q p q d :=
    Set.image_preimage_eq _ (axes e).surjective
  have h := ((axes e).submoduleMap (Submodule.span ℝ (body e p q d))).finrank_eq
  rwa [Submodule.map_span, show (axes e).toLinearMap '' body e p q d =
    region P Q p q d from he] at h

theorem body_ne {p q d r s t : ℝ} (h : region P Q p q d ≠ region P Q r s t) :
    body e p q d ≠ body e r s t :=
  fun he => h (Set.preimage_injective.mpr (axes e).surjective he)

theorem body_dim {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    Module.finrank ℝ (vectorSpan ℝ (body e p q d)) =
    Module.finrank ℝ (Submodule.span ℝ (region P Q p q d)) := by
  have hzero : (0 : E n) ∈ body e p q d := (region_properties P Q hp hq hd).1
  rw [vectorSpan_eq_span_vsub_set_right ℝ hzero]
  have he : (fun x : E n => x -ᵥ (0 : E n)) = id := funext fun x => sub_zero x
  rw [he, Set.image_id]
  exact body_rank e p q d

def ratio (P : Marked) : ℚ := (count P : ℚ) / deleted P

theorem crle_iff_ratio (P Q : Marked) : CRLE P Q ↔ ratio P = ratio Q := by
  have hp : (deleted P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Order.linearExtensionCount_pos (Rest P)).ne'
  have hq : (deleted Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Order.linearExtensionCount_pos (Rest Q)).ne'
  rw [ratio, ratio, div_eq_div_iff hp hq, CRLE, mul_comm (deleted P)]
  norm_cast

end ChanPak
