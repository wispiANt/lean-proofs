module

public import Chord.PackedRectangleEnclosures
public import Chord.ClosedPackedRectangle

@[expose] public section

/-! The compact enclosure controls the closed rectangle by continuity. -/

open Set

namespace Chord.Packing.PackedRationalRectangle

theorem Enclosure.nonneg_on_closed_rectangle {e : Enclosure} {b : ℕ} {f : ℝ → ℝ → ℝ}
    {a₀ a₁ m₀ m₁ : ℝ} (ha : a₀ < a₁) (hm : m₀ < m₁)
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (hValid : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → e.ValidAt 1 X Y
      (f ((a₀+a₁*X)/(1+X)) ((m₀+m₁*Y)/(1+Y))))
    (hSign : PackedSign (e.approx.subtract (scalar e.error)) b)
    {a m : ℝ} (hA : a ∈ Icc a₀ a₁) (hM : m ∈ Icc m₀ m₁) :
    0 ≤ f a m := by
  let S := (fun z : ℝ × ℝ => f z.1 z.2) ⁻¹' Ici (0 : ℝ)
  have hS : IsClosed S := isClosed_Ici.preimage hf
  have hInterior : Ioo a₀ a₁ ×ˢ Ioo m₀ m₁ ⊆ S := by
    rintro ⟨a,m⟩ ⟨ha',hm'⟩
    let X := (a-a₀)/(a₁-a)
    let Y := (m-m₀)/(m₁-m)
    have hx : 0 ≤ X := div_nonneg (sub_nonneg.mpr ha'.1.le) (sub_nonneg.mpr ha'.2.le)
    have hy : 0 ≤ Y := div_nonneg (sub_nonneg.mpr hm'.1.le) (sub_nonneg.mpr hm'.2.le)
    have hx' : 0 < 1+X := by positivity
    have hy' : 0 < 1+Y := by positivity
    have hX : (a₀+a₁*X)/(1+X) = a := by
      apply (div_eq_iff hx'.ne').mpr
      unfold X
      field_simp [(sub_pos.mpr ha'.2).ne']
      ring
    have hY : (m₀+m₁*Y)/(1+Y) = m := by
      apply (div_eq_iff hy'.ne').mpr
      unfold Y
      field_simp [(sub_pos.mpr hm'.2).ne']
      ring
    have h := (hValid X Y hx hy).nonneg hx hy hSign
    rwa [hX,hY] at h
  have hc := closure_minimal hInterior hS
  rw [closure_prod_eq,closure_Ioo ha.ne,closure_Ioo hm.ne] at hc
  exact hc (show (a,m) ∈ Icc a₀ a₁ ×ˢ Icc m₀ m₁ from ⟨hA,hM⟩)

end Chord.Packing.PackedRationalRectangle
