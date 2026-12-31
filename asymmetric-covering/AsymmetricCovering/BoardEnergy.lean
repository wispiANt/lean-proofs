module
public import AsymmetricCovering.BoardBad
public import AsymmetricCovering.Overlap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 2048
@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section
variable {I A J K W : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable (F : Frame I A K) (t : W → K)

theorem aggregate {Ω E : Type} [Fintype Ω] (G : Ω → Board E (LV J I A K W))
    (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) (a₀ : A)
    (q : ℕ) (ht : ∀ k, (univ.filter fun w => t w = k).card ≤ q)
    (hw : Fintype.card W ≤ q*Fintype.card K) (hU : ∀ z, (G z).live ⊆ (lineWeb F J).vertices W)
    (D L : ℝ) (hD : 0 ≤ D) (hDB : D ≤ q*(Fintype.card K:ℝ)) (hL : 0 ≤ L)
    (hd : ∀ z v, (G z).deg v ≤ q*(Fintype.card K:ℝ))
    (hpoint : ∀ x : J × Space I K, first x.2 ≠ 0 →
      (∑ z, (if Sum.inl x ∈ (G z).live then p z else 0) *
        ((G z).deg (.inl x) - D)^2) ≤ L*Fintype.card K)
    (hline : ∀ (w : W) (a : A) (l : J × Space I K), first l.2 = 0 → t w ≠ height F a l.2 →
      (∑ z, (if Sum.inr (w,a,l) ∈ (G z).live then p z else 0) *
        ((G z).deg (.inr (w,a,l)) - D)^2) ≤ L*Fintype.card K) :
    ∑ z, p z * (G z).energy D ≤
      (1 + (q:ℝ)*Fintype.card A) * (L + (q:ℝ)^2) * Fintype.card (J × Space I K) *
        Fintype.card K := by
  let V := (lineWeb F J).vertices W
  let B := badVertices F t J a₀
  let N := Fintype.card (J × Space I K)
  let M := Fintype.card K
  let H := 1 + (q:ℝ)*Fintype.card A
  have hu : ((V \ B).card:ℝ) ≤ H*N := by
    have h := (card_le_card (sdiff_subset (s := V) (t := B))).trans
      ((lineWeb F J).vertices_size M Fintype.card_pos (lines_count F J) q hw)
    unfold H
    exact_mod_cast h
  have hb : (B.card:ℝ)*M ≤ H*N := by
    unfold H
    exact_mod_cast bad_size F t (J := J) a₀ q ht
  refine (energy_from_vertices G p hp hs V B hU D _ (L*M) hD hDB hd ?_).trans ?_
  · rintro (x|⟨w,a,l⟩) hv
    · exact hpoint x (good_point F t a₀ x (mem_sdiff.mp hv).2)
    · have h := good_line F t a₀ a l w hv
      exact hline w a l h.1 h.2
  · have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ L*M by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (q:ℝ)^2*M by positivity)
    change ((V \ B).card:ℝ) * (L*M) + B.card * ((q:ℝ)*M)^2 ≤ H * (L + (q:ℝ)^2) * N * M
    calc
      _ = ((V \ B).card:ℝ) * (L*M) + B.card*M * ((q:ℝ)^2*M) := by ring
      _ ≤ _ := (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end
end AsymmetricCovering.Geometry
