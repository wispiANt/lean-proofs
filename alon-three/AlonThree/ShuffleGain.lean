module

public import AlonThree.LayoutGain
public import AlonThree.Domination

@[expose] public section

/-! # Fixing the shuffles for one descent

The spoiled physical lists are defined before the shuffles. Once these
losses are fixed, a unit outside the exceptional set for its schedule
has the same uniform bound for every presentation in its menu.
-/

namespace AlonThree.Descent
open Finset Real
open scoped Classical

variable {S C K X V I Λ : Type} [Fintype S] [Fintype C] [Fintype K] [Fintype X]
    [DecidableEq X] [Fintype V] [Fintype I] [Fintype Λ]
    {D s L k h cost : ℕ} {p t Δ x y : ℝ}

/-- Single-level failure estimate for the actual color-preserving shuffles.
The physical experiment may have auxiliary randomness. The rate t applies
to its exterior sites, while t + Δ is the child exterior rate. -/
theorem shuffle_gain (geo : Slots.Geo S C K (Fin 3)) (color : X → Fin 3)
    (child : Frame X (Fin D) V) (spl : X → I)
    (E : Λ → Finset (K × X)) (lost : Λ → Finset (C × Fin D))
    (q : Λ → ℝ) (hq : ∀ l, 0 ≤ q l) (tq : ∑ l, q l = 1)
    (spoiled : Finset Λ) (fails : (S → C → Shuffle D color) → Finset Λ)
    (hs : ∑ l ∈ spoiled, q l ≤ exp (-(2*x)))
    (few : ∀ l ∉ spoiled, (spoiledLists color (E l) (lost l) p t Δ).card ≤ h)
    (R : MixedTrial X (Fin D) (t+Δ) p)
    (small : (∑ w with ¬child.Success s L k (R.sites w) (R.slots w), R.w w) ≤ exp (-y))
    (split : ∀ a i, ((colorList color a).filter fun z => spl z = i).card *
      Fintype.card I ≤ 2*(colorList color a).card)
    (wide : 0 < Fintype.card I) (room : 4 * (cost:ℝ) ≤ Fintype.card I * (Δ/3))
    (hp : 0 ≤ p) (hd : 0 ≤ Δ)
    (slot_room : 8 ≤ (D:ℝ) * (p/2)^2)
    (site_room : ∀ a, 8 ≤ ((colorList color a).card : ℝ) * (Δ/3)^2)
    (force : ∀ w l, l ∈ fails w → ∀ σ,
      2*h ≤ (failing (shuffleLayout geo color w) child spl cost s L k (E l) (lost l) σ).card)
    (hmenu : 2 * (3 * (Fintype.card I : ℝ) + 1) ≤ y)
    (hc : (Fintype.card C : ℝ) ≤ exp (y / 6))
    (ha : 2*x ≤ Fintype.card S * (h : ℝ) * y / 3) (hx : 1 ≤ x) :
    ∃ w, ∑ l ∈ fails w, q l ≤ exp (-x) := by
  let mass : Shuffle D color → ℝ := fun _ => 1 / Fintype.card (Shuffle D color)
  have pos : (0 : ℝ) < Fintype.card (Shuffle D color) := by
    exact_mod_cast Fintype.card_pos
  have total : ∑ a, mass a = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  let discard := fun l σ => spoiledUnits (plainLayout color geo D) σ
    (spoiledLists color (E l) (lost l) p t Δ)
  let bad := fun l => shuffleBad geo color child spl s L k (E l) (lost l)
  refine layout_gain (shuffleLayout geo color) child spl E lost q hq tq mass
    (fun _ => one_div_pos.mpr pos) total spoiled discard fails bad ?_ hs ?_ ?_
    force hmenu hc ha hx
  · intro w l σ c f
    exact (mem_shuffleBad geo color child spl s L k (E l) (lost l) σ c f w).mpr
  · intro l hl σ
    exact (spoiledUnits_card (plainLayout color geo D) σ _).trans (few l hl)
  · intro l _ σ c ok f hf
    exact shuffle_unspoiled color geo child spl s L k (E l) (lost l) σ c f hf R
      small ok split wide room hp hd slot_room site_room

end AlonThree.Descent
