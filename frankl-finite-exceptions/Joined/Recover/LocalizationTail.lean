module

public import Joined.Recover.CellLayer
public import Joined.Recover.HeightLayers

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1200000 in
/-- Localization loss after discarding all classes outside the small
width window. Below the end of the height range, group rows by the
integer part of their height. Count the exceptional group separately. -/
theorem localization_tail {a : Parameters} {D S : Family a.n}
    (hSD : S ⊆ D) (hSlice : S ⊆ slice a.n a.d)
    (ref : Row a.n → ℕ) {g : ℕ} (hg : 0 < g) (hg' : 1 ≤ 2*a.ϑ^2*g)
    (hInj : Set.InjOn (fun j => j/g) (S.image ref))
    (hNear : ∀ X ∈ S, nearbyClass a 1 (ref X) X)
    (hDiam : ∀ J ∈ S.image ref, ∀ K ∈ S.image ref, |(J : ℝ)-K| ≤ a.W)
    (hr : 3 ≤ a.r) (hv : 0 < a.ϑ) (hW : 0 ≤ a.W)
    (hShift : Shifted D) (hAdm : Admissible a D)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hLocal : ∀ J ∈ S.image ref, ∀ h : ℝ, 0 ≤ h → h ≤ a.W →
      (((slice a.n a.d).filter (fun X => nearbyClass a 1 J X ∧
        h ≤ barrierHeight a J X)).card : ℝ) ≤ A*Real.exp (-c*h))
    (H : ℕ) (hH : (H : ℝ) ≤ a.W) :
    ((S.filter (fun X => (H : ℝ) ≤ barrierHeight a (ref X) X)).card : ℝ) ≤
      (26*A*((2+2/c)/(1-Real.exp (-c/2)))+A*(2+2/c))*Real.exp (-(c/2)*H) := by
  classical
  let Y (X : Row a.n) := barrierHeight a (ref X) X
  let high := S.filter (fun X => a.W ≤ Y X)
  let low := S.filter (fun X => (H : ℝ) ≤ Y X ∧ Y X < a.W)
  have hinj (R : Family a.n) (hR : R ⊆ S) :
      Set.InjOn (fun j => j/g) (R.image ref) := hInj.mono (image_subset_image hR)
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  have hG : (1 : ℝ)/a.ϑ^2/(g : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hgp,div_le_iff₀ (sq_pos_of_pos hv)]
    nlinarith only [hg']
  have hLow : (low.card : ℝ) ≤
      26*A*((2+2/c)/(1-Real.exp (-c/2)))*Real.exp (-(c/2)*H) := by
    apply height_layers_count S Y H hc (by positivity : 0 ≤ 26*A)
    intro i _ hWi
    let R := S.filter (fun X => (i : ℝ) ≤ Y X ∧ Y X < (i : ℝ)+1)
    have hR : R ⊆ S := filter_subset _ _
    have hY (X : Row a.n) (hX : X ∈ R) : (i : ℝ) ≤ Y X ∧ Y X ≤ (i : ℝ)+1 := by
      have hp := (mem_filter.mp hX).2
      exact ⟨hp.1,hp.2.le⟩
    have hh := cell_layer_count (hR.trans hSD) (hR.trans hSlice) ref g hg (hinj R hR)
      (fun X hX => hNear X (hR hX)) hr hv hShift hAdm
      (by positivity : 0 ≤ (i : ℝ)+1)
      (by positivity : 0 ≤ A*Real.exp (-c*i)) hY
      (fun j hj => hLocal j (image_subset_image hR hj) i (by positivity) hWi)
    refine hh.trans ?_
    suffices (12*((i : ℝ)+1)/a.ϑ^2)/(g : ℝ)+2 ≤ 26*((i : ℝ)+2) by
      exact (mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ A*Real.exp (-c*i))).trans_eq
        (by ring)
    have h := mul_le_mul_of_nonneg_left hG (show 0 ≤ 12*((i : ℝ)+1) by positivity)
    have he : 12*((i : ℝ)+1)*(1/a.ϑ^2/(g : ℝ))= (12*((i : ℝ)+1)/a.ϑ^2)/(g : ℝ) := by ring
    rw [he] at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) i]
  have hHigh : (high.card : ℝ) ≤ A*(2+2/c)*Real.exp (-(c/2)*H) := by
    have hR : high ⊆ S := filter_subset _ _
    have hR' := image_subset_image (f := ref) hR
    have hm := cell_mass_count high (hR.trans hSlice) ref (fun X hX => hNear X (hR hX))
      (fun X hX => (mem_filter.mp hX).2)
      (A := A*Real.exp (-c*a.W))
      (fun j hj => hLocal j (hR' hj) a.W hW le_rfl)
    have hCell := cell_cardinality hg hW (hinj high hR)
      (fun J hJ K hK => hDiam J (hR' hJ) K (hR' hK))
    have hDiv : a.W/(g : ℝ) ≤ a.W := by
      rw [div_le_iff₀ hgp]
      exact le_mul_of_one_le_right hW (by exact_mod_cast hg)
    have hCount := mul_le_mul_of_nonneg_right (hCell.trans (by linarith only [hDiv] :
      a.W/(g : ℝ)+2 ≤ a.W+2)) (show 0 ≤ A*Real.exp (-c*a.W) by positivity)
    have hExp : (a.W+2)*Real.exp (-c*a.W) ≤ (2+2/c)*Real.exp (-(c/2)*H) := by
      have h := Real.add_one_le_exp ((c/2)*a.W)
      have h₁ : (a.W+2) ≤ (2+2/c)*Real.exp ((c/2)*a.W) := by
        have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2+2/c by positivity)
        have he : (2+2/c)*((c/2)*a.W+1) = c*a.W+a.W+2+2/c := by
          field_simp [hc.ne'] <;> ring
        rw [he] at h₂
        linarith only [h₂,mul_nonneg hc.le hW,show 0 ≤ 2/c by positivity]
      calc
        _ ≤ ((2+2/c)*Real.exp ((c/2)*a.W))*Real.exp (-c*a.W) :=
          mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
        _ = (2+2/c)*Real.exp (-(c/2)*a.W) := by
          rw [mul_assoc,← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hH hc.le]))
          (by positivity)
    exact (hm.trans hCount).trans (by
      have hh := mul_le_mul_of_nonneg_left hExp hA
      nlinarith only [hh])
  have hsub : S.filter (fun X => (H : ℝ) ≤ Y X) ⊆ low ∪ high := by
    intro X hX
    obtain ⟨hXS,hXH⟩ := mem_filter.mp hX
    by_cases hWY : a.W ≤ Y X
    · exact mem_union_right _ (mem_filter.mpr ⟨hXS,hWY⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hXS,hXH,lt_of_not_ge hWY⟩)
  have hCount : ((S.filter (fun X => (H : ℝ) ≤ Y X)).card : ℝ) ≤
      (low.card : ℝ)+(high.card : ℝ) := by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact hCount.trans ((add_le_add hLow hHigh).trans_eq (by ring))

end Window.Recover
