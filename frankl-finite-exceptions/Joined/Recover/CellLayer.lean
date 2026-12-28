module

public import Joined.Recover.CellCardinality
public import Joined.Recover.LocalBarrierCounts

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- Sum the common bound across the occupied reference cells. -/
theorem cell_mass_count {a : Parameters} (S : Family a.n) (hSlice : S ⊆ slice a.n a.d)
    (ref : Row a.n → ℕ) (hNear : ∀ X ∈ S, nearbyClass a 1 (ref X) X)
    {h A : ℝ} (hHeight : ∀ X ∈ S, h ≤ barrierHeight a (ref X) X)
    (hLocal : ∀ J ∈ S.image ref,
      (((slice a.n a.d).filter (fun X => nearbyClass a 1 J X ∧
        h ≤ barrierHeight a J X)).card : ℝ) ≤ A) :
    (S.card : ℝ) ≤ ((S.image ref).card : ℝ)*A := by
  classical
  let R := S.image ref
  let F (J : ℕ) := S.filter (fun X => ref X=J)
  have he : ∑ J ∈ R, (F J).card = S.card := by
    simp only [F,card_eq_sum_ones]
    exact sum_fiberwise_of_maps_to (fun X hX => mem_image_of_mem _ hX) (fun _ => 1)
  have hF (J : ℕ) (hJ : J ∈ R) : ((F J).card : ℝ) ≤ A := by
    have hsub : F J ⊆ (slice a.n a.d).filter (fun X => nearbyClass a 1 J X ∧
        h ≤ barrierHeight a J X) := by
      intro X hX
      obtain ⟨hx,hr⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hSlice hx,hr ▸ ⟨hNear X hx,hHeight X hx⟩⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hLocal J hJ)
  have hc : ∑ J ∈ R, ((F J).card : ℝ) = S.card := by exact_mod_cast he
  calc
    _ = ∑ J ∈ R, ((F J).card : ℝ) := hc.symm
    _ ≤ (R.card : ℝ)*A := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hF


set_option maxHeartbeats 900000 in
/-- Count an occupied height layer by its reference cells. The width and
admissibility conditions enter only through the count of occupied cells. -/
theorem cell_layer_count {a : Parameters} {D S : Family a.n} (hSD : S ⊆ D)
    (hSlice : S ⊆ slice a.n a.d) (ref : Row a.n → ℕ) (g : ℕ) (hg : 0 < g)
    (hInj : Set.InjOn (fun j => j/g) (S.image ref))
    (hNear : ∀ X ∈ S, nearbyClass a 1 (ref X) X)
    (hr : 3 ≤ a.r) (hv : 0 < a.ϑ) (hShift : Shifted D) (hAdm : Admissible a D)
    {h H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hHeight : ∀ X ∈ S, h ≤ barrierHeight a (ref X) X ∧ barrierHeight a (ref X) X ≤ H)
    (hLocal : ∀ J ∈ S.image ref,
      (((slice a.n a.d).filter (fun X => nearbyClass a 1 J X ∧
        h ≤ barrierHeight a J X)).card : ℝ) ≤ A) :
    (S.card : ℝ) ≤ ((12*H/a.ϑ^2)/(g : ℝ)+2)*A := by
  let R := S.image ref
  have hR := barrier_cell_cardinality (a := a) (D := D) (R := R)
    hg hH hr hv hShift hAdm hInj (by
      intro J hJ
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hJ
      exact ⟨X,hSD hX,(hHeight X hX).2⟩)
  exact (cell_mass_count S hSlice ref hNear (fun X hX => (hHeight X hX).1) hLocal).trans
    (mul_le_mul_of_nonneg_right hR hA)

end Window.Recover
