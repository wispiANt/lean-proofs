module

public import Joined.Location.UniformOneStep

@[expose] public section

namespace Window.Location

open Finset

/-- A uniform insertion into a mesh of the same length is the identity. -/
theorem insertion_test_self {M : ℕ} (f : Test M) : insertionTest (n := M) f = f := by
  ext X
  unfold insertionTest
  have hs : slice M M = {univ} := by
    ext I
    constructor
    · intro hi
      have hc := mem_slice.mp hi
      have he : I = univ := eq_of_subset_of_card_le (subset_univ I)
        (by rw [card_univ,Fintype.card_fin,hc])
      simp only [he,mem_singleton]
    · intro hi
      rw [mem_singleton.mp hi]
      exact mem_slice.mpr (by simp)
  simp only [Nat.choose_self,Nat.cast_one,div_one]
  let I : ↥(slice M M) := ⟨univ,mem_slice.mpr (by simp)⟩
  have hI : (slice M M).attach = {I} := by
    ext J
    simp only [mem_attach,true_iff,mem_singleton]
    exact Subtype.ext (mem_singleton.mp (hs ▸ J.property))
  rw [hI,sum_singleton]
  have he : ((univ : Row M).orderEmbOfFin (by simp)).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro x
    change ((univ : Row M).orderEmbOfFin (by simp)) x = x
    exact congrFun (orderEmbOfFin_unique (by simp : (univ : Row M).card = M)
      (f := id) (fun _ => mem_univ _) strictMono_id).symm x
  change f (X.map ((univ : Row M).orderEmbOfFin (by simp)).toEmbedding) = f X
  rw [he, map_refl]

/-- Uniform increasing insertion preserves shifted tests. -/
theorem insertion_test_shifted {l L d : ℕ} (hl : l ≤ L)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (insertionTest (n := l) f) := by
  let R (I : ↥(slice L l)) := I.val.orderEmbOfFin (mem_slice.mp I.property)
  have hp : (0:ℝ) < L.choose l := by exact_mod_cast Nat.choose_pos hl
  constructor
  · intro X hX
    unfold insertionTest
    refine ⟨div_nonneg (sum_nonneg fun I _ =>
      (hf.1 _ (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX)))).1) hp.le,?_⟩
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    calc
      _ ≤ ∑ _ ∈ (slice L l).attach, (1:ℝ) :=
        sum_le_sum fun I _ => (hf.1 _ (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX)))).2
      _ = _ := by simp [slice,card_powersetCard]
  · intro X hX x hx y hy hxy
    unfold insertionTest
    apply div_le_div_of_nonneg_right _ hp.le
    apply sum_le_sum
    intro I _
    let e := R I
    have hMem : e y ∉ X.map e.toEmbedding := by
      intro h
      obtain ⟨z,hz,he⟩ := mem_map.mp h
      exact hy (e.injective he ▸ hz)
    have hf' := hf.2 (X.map e.toEmbedding) (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX))) (e x)
      (mem_map.mpr ⟨x,hx,rfl⟩) (e y) hMem (e.strictMono hxy)
    change f (X.map e.toEmbedding) ≤ f ((rightShift X x y).map e.toEmbedding)
    unfold rightShift at hf' ⊢
    rw [map_insert,map_erase]
    exact hf'

end Window.Location
