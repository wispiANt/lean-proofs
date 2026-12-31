module
public import AsymmetricCovering.Universe
set_option synthInstance.maxSize 2048

/-! Unreserved-point matching in Ye §5.3. -/
@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
open scoped Classical
noncomputable section
variable {I A J K W : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable (F : Frame I A K) (reserved marked : J → Space I K → Prop) (target : W → K)

def firstLive : Web.Vertex (J × Space I K) A (J × Space I K) W → Prop
  | .inl (h,z) => ¬reserved h z ∧ ∀ a, ¬ marked h (foot F a z)
  | .inr (w,a,h,z) => ¬marked h z ∧ ∀ b, F.row a ≠ F.row b →
      ¬marked h (mark F a b z (target w))

def firstSet := ((lineWeb F J).vertices W).filter (firstLive F reserved marked target)

def firstOffers (d : ℕ) :=
  (lineWeb F J).offers d (fun _ _ => (∅ : Finset Unit))
    (fun _ : Unit → Unit => firstSet F reserved marked target) (fun _ _ _ _ _ => Iff.rfl)

theorem first_eligibility {p : ℕ} (h : J) (z : Space I K) (w : W) :
    (lineWeb F J).tile (p := p) (.inl ((h,z),w)) ⊆ firstSet F reserved marked target ↔
      (¬reserved h z ∧ ∀ a, ¬ marked h (foot F a z)) ∧
      ∀ a b, F.row a ≠ F.row b → ¬marked h (mark F a b z (target w)) := by
  rw [firstSet,Web.tile_live]
  simp only [firstLive,lineWeb]
  have he (a b : A) (hab : F.row a ≠ F.row b) :
      mark F a b (foot F a z) (target w) = mark F a b z (target w) := by
    have hn : a ≠ b := fun h => hab (congrArg F.row h)
    have hm := mark_along F hn z (target w) (0-first z)
    rw [ray_sub,ray_zero,zero_sub,← sub_eq_add_neg] at hm
    exact hm
  apply and_congr_right
  intro hp
  constructor
  · intro hl a b hab
    rw [← he a b hab]
    exact (hl a).2 b hab
  · intro hl a
    exact ⟨hp.2 a,fun b hab => by rw [he a b hab]; exact hl a b hab⟩

theorem first_scale (d : ℕ) (H : ℝ)
    (hd : 0 < d) (hn : 0 < Fintype.card (J × Space I K))
    (hw : Fintype.card W ≤ Fintype.card K) (hk : Fintype.card K ≤ d)
    (large : 2*(Fintype.card A:ℝ) ≤ Fintype.card (J × Space I K))
    (cap : (d:ℝ) ≤ H*Fintype.card (J × Space I K))
    (hh : 1+(Fintype.card A:ℝ) ≤ H) :
    ((firstOffers F reserved marked target d).board univ (firstSet F reserved marked target)
      (fun _ => ())).Scale (Fintype.card A) d (Fintype.card (J × Space I K)) H := by
  refine (lineWeb F J).scale d (fun _ _ => (∅ : Finset Unit))
    (fun _ : Unit → Unit => firstSet F reserved marked target) (fun _ _ _ _ _ => Iff.rfl)
    (fun _ => ()) H hd hn (hw.trans hk) (fun a l => (fiber_le F a l).trans hk) large cap ?_
  have hs := (lineWeb F J).vertices_size (Fintype.card K) Fintype.card_pos
    (lines_count F J) 1 (by simpa using hw : Fintype.card W ≤ 1*Fintype.card K)
  rw [one_mul] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  exact_mod_cast (card_filter_le _ _).trans hs

end
end AsymmetricCovering.Geometry
