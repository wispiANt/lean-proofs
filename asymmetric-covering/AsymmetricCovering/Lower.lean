module
public import AsymmetricCovering.Minimum

public section
namespace AsymmetricCovering
open Finset

/-- Count only centers meeting a prescribed upper weight cutoff. -/
theorem truncated_sphere_bound (n R w : ℕ) :
    (univ.filter (fun x : Word n => x.card ≤ w)).card ≤
      D n R * ∑ j ∈ range (R+1), (w+R).choose j := by
  obtain ⟨C,hC,hmin⟩ := minimum_exists n R
  let C' := C.filter fun c => c.card ≤ w+R
  let ball := fun c : Word n => (range (R+1)).biUnion fun j =>
    (c.powersetCard j).image (fun u => c \ u)
  have hs : (univ.filter (fun x : Word n => x.card ≤ w)) ⊆ C'.biUnion ball := by
    intro x hx
    have hw := (mem_filter.mp hx).2
    obtain ⟨c, hc, hxc, hd⟩ := hC x
    have he := card_sdiff_add_card_eq_card hxc
    refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hc, by omega⟩, ?_⟩
    refine mem_biUnion.mpr ⟨(c \ x).card, mem_range.mpr (by omega), ?_⟩
    exact mem_image.mpr ⟨c \ x, mem_powersetCard.mpr ⟨sdiff_subset,rfl⟩,
      Finset.sdiff_sdiff_eq_self hxc⟩
  have hsize : C'.card ≤ D n R := by rw [← hmin]; exact card_filter_le C _
  calc
    _ ≤ ∑ c ∈ C', (ball c).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _c ∈ C', ∑ j ∈ range (R+1), (w+R).choose j := by
      refine sum_le_sum fun c hc => card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
      apply card_image_le.trans
      rw [card_powersetCard]
      exact Nat.choose_le_choose j (mem_filter.mp hc).2
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hsize

end AsymmetricCovering
