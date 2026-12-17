module
public import FiskMinors
public section
open Polynomial
namespace Fisk

theorem question5 : Good witnessF ∧ Good witnessG ∧ Pencil witnessF witnessG ∧
    printed witnessF witnessG = -1 ∧ ¬ Good (printed witnessF witnessG) := ⟨goodF, goodG, stablePencil, determinant, determinant.symm ▸ bad⟩
theorem question6 : Full witnessB ∧ Stable witnessB ∧ slice witnessB = -1 ∧
    ¬ Good (slice witnessB) := ⟨fullB, stableB, sliceB, sliceB.symm ▸ bad⟩
theorem corrected (f g : P) (hf : Good f) (hg : Good g) (hp : Pencil f g) :
    printed f g = -D f g ∧ (D f g = 0 ↔ PropTo f g) ∧
    (¬ PropTo f g → (D f g).natDegree + 1 = f.natDegree ∧ Good (D f g)) := by
  have hd := hf.deletions hg hp
  refine ⟨printed_eq f g, D_zero hf.nonpos hd, fun hn => ?_⟩
  have h := D_result hf.nonpos hd hn
  exact ⟨h.1, h.2.2.2 (hf.1 _ (Nat.zero_le _))⟩
theorem weighted (w : ℕ → ℝ) (hw : w 0 = 1) :
    (Pairs w ↔ Singles (delta w)) ∧ (Singles (delta w) ↔ Tests (delta w)) := by
  exact ⟨⟨Pairs.singles, fun h => h.tests.pairs hw⟩,
    ⟨Singles.tests, fun h => h.diag.strict hw⟩⟩
theorem interlacing (w : ℕ → ℝ) (hw : w 0 = 1) (ht : Tests (delta w))
    (f g : P) (hf : Good f) (hg : Good g) (hp : Pencil f g) (hn : ¬ PropTo f g) :
    Pencil (U (delta w) f) (Dw w f g) := by
  obtain ⟨_,hnp,hc,_⟩ := ht.diag.pair hw hf.nonpos (hf.deletions hg hp) hn
  exact cert_pencil hc hnp (ht.diag.strict hw f hf)
theorem correctedSlice (F : B) (hs : Stable F)
    (hc : ∀ i j, 0 ≤ (F.coeff j).coeff i) :
    let f := F.coeff 0
    let g := F.coeff 1
    slice F = -D f g ∧ (D f g = 0 ↔ f = 0 ∨ PropTo f g) ∧
    (D f g ≠ 0 → (D f g).natDegree + 1 = f.natDegree ∧
      (∀ k, 0 ≤ (D f g).coeff k) ∧
      ∀ z : ℂ, val (D f g) z = 0 → z.im = 0 ∧ z.re ≤ 0) := by
  intro f g
  refine ⟨slice_eq F, ?_, ?_⟩
  · constructor
    · intro he
      by_cases hf : f = 0
      · exact Or.inl hf
      right
      by_cases hg : g = 0
      · exact ⟨0, by simp [hg]⟩
      exact (D_zero (hs.slice_nonpos hc hf) (hs.slice_deletions hc hf hg)).mp he
    · rintro (h|h)
      · rw [h, D_left_zero]
      exact D_prop h
  · intro hn
    have hf : f ≠ 0 := fun e => hn (by rw [e,D_left_zero])
    have hg : g ≠ 0 := fun e => hn (D_prop ⟨0, by simp [e]⟩)
    obtain ⟨hd,hp,ha,_⟩ := D_result (hs.slice_nonpos hc hf)
      (hs.slice_deletions hc hf hg) (fun h => hn (D_prop h))
    exact ⟨hd, hp.coeff_nonneg, fun _ => ha.roots⟩
end Fisk
