module

public import OrdinaryDiversity.Leaf
public import OrdinaryDiversity.ShadowStepProof

@[expose] public section

namespace FranklWang.Replay
open ShadowStep
variable {ι : Type} {s : Finset ι} {h a : ι → ℝ} {m t x y : ℕ}
variable {z δ R T H : ℝ} {cap : Box} {point : Bool}

abbrev LayerInput (s : Finset ι) (h a : ι → ℝ) (m t : ℕ) (z δ R T : ℝ) :=
  Input s h a m (prob m t) (nextProb m t) (weight t) (sigma m) (energy₁ m t)
    (energy₂ m t) z δ R T

/-- Both branches of the compact replay advance a single layer. -/
theorem advance_bound (ht : 4 ≤ t) (hm : 2*t ≤ m) (hx : 0 < x)
    (g : LayerInput s h a m t z δ R T)
    (hg : Encl cap H) (hh : 0 ≤ H) (hz : (x : ℝ) ≤ z*S)
    (hc : ∀ i ∈ s, h i ≤ H+(z-normTick x)/prob m t)
    (adv : advance m t x y cap point = true) : (y : ℝ) ≤ (z+δ)*S := by
  have zero := unit_pos
  have hp : 0 < normTick x := div_pos (Nat.cast_pos.mpr hx) zero
  have hz' : normTick x ≤ z := (div_le_iff₀ zero).mpr hz
  apply (div_le_iff₀ zero).mp
  change normTick y ≤ z+δ
  simp only [advance,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at adv
  rcases adv with rfl | ⟨hxy,adv⟩
  · exact hz'.trans (le_add_of_nonneg_right g.hd)
  by_contra! bad
  have q := slice_params ht hm
  have vals := slice_numeric ht hm
  split at adv
  · next _ =>
    obtain ⟨r,hr,he,_,hs,hn⟩ := leaf_sound q vals hg hh le_rfl le_rfl hxy.le adv
    have sl := hs rfl
    rw [sub_self,zero_div,add_zero] at hn
    exact hn (at_point q g bad.le hp hz' sl.1.le hh hc he hr sl.2)
  · have high : z*S ≤ y := (le_div_iff₀ zero).mp
      ((le_add_of_nonneg_right g.hd).trans bad.le)
    obtain ⟨l,u,hl,hu,hlz,hzu,hc'⟩ := split_coverage adv hz high
    have hlu : l ≤ u := by exact_mod_cast hlz.trans hzu
    obtain ⟨r,hr,he,_,_,hn⟩ := leaf_sound q vals hg hh hl hlu hu hc'
    have hl' := normTick_mono hl
    have pos := add_nonneg hh (div_nonneg (sub_nonneg.mpr hl') q.hp.le)
    apply hn
    refine interval q g bad.le (hp.trans_le hl') ((div_le_iff₀ zero).mpr hlz)
      ((le_div_iff₀ zero).mpr hzu) pos ?_ he hr
    intro i hi
    exact (hc i hi).trans (le_of_eq (by ring))

end FranklWang.Replay
