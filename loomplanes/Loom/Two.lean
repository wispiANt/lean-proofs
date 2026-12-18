module
public import Loom.Linear
public import Loom.Peak
public import Loom.Saturation

public section
namespace Loom.Data
open Finset
variable {V : Type} [DecidableEq V] {m : ℕ}
variable {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}

/-- At rank two the star bound forbids any exact edge. Every edge is
therefore shared, so linearity follows directly from uniformity. -/
theorem two (d : Data 2 H w) (hm : m = 4) : ∀ i, Plane 2 (H i) := by
  intro i
  have eq (e f : Finset V) (he : e.card = 2) (hf : f.card = 2)
      (hc : 2 ≤ (e ∩ f).card) : e = f := by
    exact (eq_of_subset_of_card_le inter_subset_left (he.trans_le hc)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hf.trans_le hc))
  have shared (e) (he : e ∈ H i) : ∃ j, i ≠ j ∧ e ∈ H j := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [d.hs.1 i e he]; omega)
    have hn : ¬ Exact H i e := by
      intro hx
      have bad := star_bound (by decide) hm.ge d.hs (d.integral_cover (by decide)) v {i} (by
        intro j hj
        rw [mem_singleton.mp hj]
        exact ⟨e,he,hv,hx⟩)
      simp at bad
    obtain ⟨j,hij,f,hf,hc,_⟩ := d.peak he hn
    exact ⟨j,hij,(eq e f (d.hs.1 i e he) (d.hs.1 j f hf) hc).symm ▸ hf⟩
  refine linear_plane (by decide) (d.hs.1 i) ?_ (d.mass i).ge (d.cap i) ?_
  · intro e he f hf hne
    obtain ⟨j,hij,hj⟩ := shared e he
    have pos := card_pos.mpr (d.hs.2 j i hij.symm e hj f hf)
    have bad : ¬ 2 ≤ (e ∩ f).card :=
      fun h => hne (eq e f (d.hs.1 i e he) (d.hs.1 i f hf) h)
    omega
  intro e he
  obtain ⟨j,hij,hj⟩ := shared e he
  have h := d.weight_bound hij he hj
  rw [inter_self, d.hs.1 i e he, delta, threshold] at h
  push_cast at h ⊢
  linarith

end Loom.Data
