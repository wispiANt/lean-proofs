module
public import AsymmetricCovering.ReservedVariance
import Mathlib.Tactic.Ring

/-! Residual tests for the reserved matching along a line, Ye Lemma 10.
On the live event one mating pair's mark and one exclusion test are supplied. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) {κ : I} (z : Space I K) (w : K) (a : Dir F I)
  (c : I → U)

def remM (κ : I) (x : K) (m : Space I K → Bool) :=
  ∀ b ∈ T.lineMarks κ z w a x, m b = true

def remB (κ : I) (x : K) (B : Exclusions F I K U) :=
  ∀ g : Dir F I, g ≠ a → (g.2,c g.1) ∈ B (T.testBlock κ (z + ray T.frame a x) w g)

omit [Fintype K] in
theorem localM (x : K) : event (T.lineMarks κ z w a x) (T.remM z w a κ x) := by
  intro m n h
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  rw [h _ hb]

omit [Fintype K] [Fintype U] in
theorem localB (x : K) : event (T.lineBlocks κ z w a x) (T.remB z w a c κ x) := by
  intro B C h
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  rw [h _ (mem_image_of_mem _ (mem_erase.mpr ⟨hg,mem_univ g⟩))]

omit [Fintype K] [Fintype U] in
theorem live_rem (hκ : κ ≠ 0) (x : K) (m : Space I K → Bool) (B : Exclusions F I K U)
    (ha : T.passes κ z w c m B a) :
    (∀ g, T.passes κ (z + ray T.frame a x) w c m B g) ↔
      T.remM z w a κ x m ∧ T.remB z w a c κ x B := by
  have ht := T.tests_along (z := z) (w := w) hκ a x
  constructor
  · intro h
    constructor
    · intro b hb
      obtain ⟨g,_,rfl⟩ := mem_image.mp hb
      exact (h g).1
    · exact fun g _ => (h g).2
  · rintro ⟨h1,h2⟩ g
    constructor
    · by_cases he : g = a
      · rw [he,ht.1]; exact ha.1
      by_cases hf : g = T.mate κ a
      · have hm : T.testMark κ (z + ray T.frame a x) w (T.mate κ a) =
            T.testMark κ (z + ray T.frame a x) w a := by
          rw [testMark,testMark,T.mate_mate]
          exact mark_symm T.frame (T.mate_ne hκ a).symm _ _
        rw [hf,hm,ht.1]
        exact ha.1
      exact h1 _ (mem_image_of_mem _ (mem_erase.mpr
        ⟨hf,mem_erase.mpr ⟨he,mem_univ g⟩⟩))
    · by_cases he : g = a
      · rw [he,ht.2]; exact ha.2
      exact h2 _ he

omit [Fintype K] in
theorem rem_card (hκ : κ ≠ 0) (x : K) (hr : regular T.frame (z + ray T.frame a x) w) :
    (T.lineMarks κ z w a x).card = Fintype.card (Dir F I)/2 - 1 := by
  let f := T.testMark κ (z + ray T.frame a x) w
  have he : T.lineMarks κ z w a x = (univ.image f).erase (f a) := by
    ext b
    constructor
    · intro hb
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
      obtain ⟨h1,h2⟩ := mem_erase.mp hg
      refine mem_erase.mpr ⟨fun h => ?_,mem_image_of_mem f (mem_univ g)⟩
      exact h1 (((T.equal_tests hκ hr g a).mp h).resolve_left (mem_erase.mp h2).1)
    · intro hb
      obtain ⟨hn,hi⟩ := mem_erase.mp hb
      obtain ⟨g,_,rfl⟩ := mem_image.mp hi
      have hg := mt (T.equal_tests hκ hr g a).mpr hn
      exact mem_image_of_mem f (mem_erase.mpr ⟨fun h => hg (.inr h),
        mem_erase.mpr ⟨fun h => hg (.inl h),mem_univ g⟩⟩)
  rw [he,card_erase_of_mem (mem_image_of_mem _ (mem_univ a)),
    ← T.mark_count hκ hr,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem rem_mark_law (hκ : κ ≠ 0) (x : K) (hr : regular T.frame (z + ray T.frame a x) w)
    (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
    (q : ℝ) (hq : ∀ b, p b true = q) :
    prob p (T.remM z w a κ x) = q ^ (Fintype.card (Dir F I)/2 - 1) := by
  rw [← T.rem_card z w a hκ x hr]
  exact cylinder p hp _ (fun _ u => u = true) _ (by intro b _; simp [hq])

theorem rem_table_law (hκ : κ ≠ 0) (x : K) (hr : regular T.frame (z + ray T.frame a x) w)
    (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
    (β : ℝ) (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β) :
    prob t (T.remB z w a c κ x) = β ^ (Fintype.card (Dir F I) - 1) := by
  let S : Finset (Dir F I) := univ.erase a
  let f := fun g : S => T.testBlock κ (z + ray T.frame a x) w g.val
  have hi : Function.Injective f := (T.test_injective hκ hr.1 w).comp Subtype.val_injective
  have he := distinct_tests t ht f hi (fun g u => (g.val.2,c g.val.1) ∈ u) β
    (by intro g; exact hb _ _)
  rw [Fintype.card_coe,show S.card = Fintype.card (Dir F I) - 1 by
    rw [show S = univ.erase a from rfl,card_erase_of_mem (mem_univ a),card_univ]] at he
  unfold remB
  simpa only [S,f,Subtype.forall,mem_erase,mem_univ,and_true] using he

end
end AsymmetricCovering.Geometry.Tower
