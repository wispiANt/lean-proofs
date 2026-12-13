module

public import Alspach.Circulant

@[expose] public section

/-!
# Multiplier isomorphisms `x ↦ a x` of circulants

* `circulant_congr`: `⟨S⟩_n = ⟨T⟩_n` when every difference of one is `±` a difference of the other
  (so `aS` may be normalised into `[1, n/2]`);
* `circulant_image_mul`: a unit `a` maps `⟨S⟩_n` onto `⟨aS⟩_n`, `aS = {(a s).val : s ∈ S}`;
* `IsPacking.mul` / `IsDecomp.mul`: decompositions are carried along, lengths unchanged.
-/

namespace Alspach

variable {n : ℕ} [NeZero n]

/-- One inclusion of `circulant_congr`. -/
theorem circulant_subset_of_pm {S T : Finset ℕ}
    (h : ∀ s ∈ S, ∃ t ∈ T, (t : ZMod n) = s ∨ (t : ZMod n) = -(s : ZMod n)) :
    circulant n S ⊆ circulant n T := by
  intro e he
  obtain ⟨hd, x, s, hs, rfl⟩ := mem_circulant.1 he
  obtain ⟨t, ht, h1 | h1⟩ := h s hs
  · exact mem_circulant.2 ⟨hd, x, t, ht, by rw [h1]⟩
  · refine mem_circulant.2 ⟨hd, x + s, t, ht, ?_⟩
    rw [h1, add_neg_cancel_right]
    exact Sym2.eq_swap

/-- Circulants depend only on the differences up to sign. -/
theorem circulant_congr {S T : Finset ℕ}
    (hST : ∀ s ∈ S, ∃ t ∈ T, (t : ZMod n) = s ∨ (t : ZMod n) = -(s : ZMod n))
    (hTS : ∀ t ∈ T, ∃ s ∈ S, (s : ZMod n) = t ∨ (s : ZMod n) = -(t : ZMod n)) :
    circulant n S = circulant n T :=
  Finset.Subset.antisymm (circulant_subset_of_pm hST) (circulant_subset_of_pm hTS)

/-- The differences `aS`, as natural numbers in `[0, n)`. -/
def mulDiffs (a : ZMod n) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun s : ℕ => (a * (s : ZMod n)).val)

omit [NeZero n] in
theorem mul_left_injective_unit (a : (ZMod n)ˣ) :
    Function.Injective (fun x : ZMod n => (a : ZMod n) * x) := by
  intro x y h
  have h' := congrArg (fun z => ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * z) h
  simpa only [Units.inv_mul_cancel_left] using h'

/-- A unit `a` maps `⟨S⟩_n` onto `⟨aS⟩_n`. -/
theorem circulant_image_mul (a : (ZMod n)ˣ) (S : Finset ℕ) :
    (circulant n S).image (Sym2.map (fun x : ZMod n => (a : ZMod n) * x)) =
      circulant n (mulDiffs (a : ZMod n) S) := by
  have hf := mul_left_injective_unit a
  ext e
  rw [Finset.mem_image, mem_circulant]
  constructor
  · rintro ⟨e0, he0, rfl⟩
    obtain ⟨hd, x, s, hs, rfl⟩ := mem_circulant.1 he0
    refine ⟨(Sym2.isDiag_map hf).not.2 hd, (a : ZMod n) * x, (a * (s : ZMod n)).val,
      Finset.mem_image_of_mem _ hs, ?_⟩
    rw [ZMod.natCast_zmod_val, ← mul_add]
    rfl
  · rintro ⟨hd, y, t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have hmap : Sym2.map (fun x : ZMod n => (a : ZMod n) * x)
        s(((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y, ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y + (s : ZMod n)) =
        s(y, y + (((a : ZMod n) * (s : ZMod n)).val : ZMod n)) := by
      have h1 : (a : ZMod n) * (((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y) = y :=
        Units.mul_inv_cancel_left a y
      rw [ZMod.natCast_zmod_val]
      show s((a : ZMod n) * (((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y),
        (a : ZMod n) * (((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y + (s : ZMod n))) = _
      rw [mul_add, h1]
    refine ⟨s(((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y, ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y + (s : ZMod n)),
      mem_circulant.2 ⟨?_, _, s, hs, rfl⟩, hmap⟩
    intro hd0
    apply hd
    have h0 := (Sym2.isDiag_map hf).2 hd0
    rwa [hmap] at h0

theorem IsPacking.mul {S : Finset ℕ} {cs : List (List (ZMod n))} (h : IsPacking (circulant n S) cs)
    (a : (ZMod n)ˣ) :
    IsPacking (circulant n (mulDiffs (a : ZMod n) S))
      (cs.map (List.map (fun x : ZMod n => (a : ZMod n) * x))) := by
  have h' := h.map (mul_left_injective_unit a)
  rwa [circulant_image_mul] at h'

/-- A unit multiplier carries an `(M)`-decomposition of `⟨S⟩_n` to one of `⟨aS⟩_n`
(same lengths: `map_length_map`). -/
theorem IsDecomp.mul {S : Finset ℕ} {cs : List (List (ZMod n))} (h : IsDecomp (circulant n S) cs)
    (a : (ZMod n)ˣ) :
    IsDecomp (circulant n (mulDiffs (a : ZMod n) S))
      (cs.map (List.map (fun x : ZMod n => (a : ZMod n) * x))) := by
  have h' := h.map (mul_left_injective_unit a)
  rwa [circulant_image_mul] at h'

end Alspach
