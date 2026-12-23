module

public import ArStar.Basic

@[expose] public section

/-! Contracting a pair of points, and averaging over all pairs. -/

namespace ArStar

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Colours of proper sets which do not separate `x` and `y`. -/
def vis (f : Finset W → ℕ) (x y : W) : Finset ℕ :=
  ((proper W).filter fun S => (x ∈ S ↔ y ∈ S)).image f

lemma vis_card_le {r : ℕ} (h : Bound r) (hW : Fintype.card W = r + 1) {f : Finset W → ℕ}
    (hf : Good f) {x y : W} (hxy : x ≠ y) :
    (vis f x y).card ≤ (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) := by
  classical
  let W' := {w : W // w ≠ y}
  let p : W → W' := fun w => if hw : w = y then ⟨x, hxy⟩ else ⟨w, hw⟩
  let P : Finset W' → Finset W := fun S => univ.filter fun w => p w ∈ S
  have hp : ∀ w : W', p w.1 = w := by
    intro w
    change dite _ _ _ = _
    rw [dite_eq_right w.2]
  have hP0 : ∀ S : Finset W', S ≠ ∅ → P S ≠ ∅ := by
    intro S hS hP
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hS
    have : w.1 ∈ P S := by simp [P, hp, hw]
    rw [hP] at this; simp at this
  have hP1 : ∀ S : Finset W', S ≠ univ → P S ≠ univ := by
    intro S hS hP
    apply hS
    ext w
    have : w.1 ∈ P S := by rw [hP]; simp
    simpa [P, hp] using this
  have hPc : ∀ S : Finset W', P Sᶜ = (P S)ᶜ := by intro S; ext w; simp [P]
  have hPu : ∀ A D : Finset W', P (A ∪ D) = P A ∪ P D := by
    intro A D; ext w; simp [P]
  have hg : Good fun S => f (P S) := by
    constructor
    · intro S h0 h1
      simp only [hPc]; exact hf.compl _ (hP0 S h0) (hP1 S h1)
    · intro A D hA hD hd hu hne
      simp only [hPu]
      refine hf.tri _ _ (hP0 A hA) (hP0 D hD) ?_ (by rw [← hPu]; exact hP1 _ hu) hne
      rw [Finset.disjoint_left] at hd ⊢
      intro w hw hw'
      simp only [P, mem_filter, mem_univ, true_and] at hw hw'
      exact hd hw hw'
  have hsub : vis f x y ⊆ colours fun S => f (P S) := by
    intro i hi
    simp only [vis, mem_image, mem_filter, mem_proper] at hi
    obtain ⟨S, ⟨⟨h0, h1⟩, hs⟩, rfl⟩ := hi
    have hS : P (univ.filter fun w : W' => w.1 ∈ S) = S := by
      ext w
      by_cases hw : w = y
      · subst hw; simp [P, p, hs]
      · simp [P, p, hw]
    refine mem_colours.2 ⟨univ.filter fun w : W' => w.1 ∈ S, ?_, ?_, by simp only [hS]⟩
    · intro h; apply h0; rw [← hS, h]; ext w; simp [P]
    · intro h; apply h1; rw [← hS, h]; ext w; simp [P]
  have hcard : Fintype.card W' = r := by
    have : Fintype.card W' = Fintype.card W - 1 := by
      have h1 := Fintype.card_subtype_compl (fun w : W => w = y)
      rw [Fintype.card_subtype_eq] at h1
      convert h1
    omega
  exact (card_le_card hsub).trans (h.apply hcard hg)

/-- Number of ordered pairs of distinct points not separated by some set of colour `i`. -/
def npairs (f : Finset W → ℕ) (i : ℕ) : ℕ :=
  ((univ : Finset W).offDiag.filter fun q => i ∈ vis f q.1 q.2).card

lemma sum_npairs_le {r : ℕ} (h : Bound r) (hW : Fintype.card W = r + 1) {f : Finset W → ℕ}
    (hf : Good f) :
    ∑ i ∈ colours f, npairs f i ≤
      (r + 1) * r * ((r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2)) := by
  have h1 : ∑ i ∈ colours f, npairs f i
      = ∑ q ∈ (univ : Finset W).offDiag, ((colours f).filter fun i => i ∈ vis f q.1 q.2).card := by
    simp only [npairs, card_filter]
    exact sum_comm
  have hc : (univ : Finset W).offDiag.card = (r + 1) * r := by
    rw [offDiag_card, card_univ, hW]; rw [← Nat.mul_sub_one]; simp
  rw [h1, ← hc, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  rintro ⟨x, y⟩ hq
  have hxy : x ≠ y := by simpa using hq
  exact (card_le_card fun i hi => (mem_filter.1 hi).2).trans (vis_card_le h hW hf hxy)

lemma npairs_ge {f : Finset W → ℕ} {S : Finset W} (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    S.card * (S.card - 1) + (Fintype.card W - S.card) * (Fintype.card W - S.card - 1)
      ≤ npairs f (f S) := by
  have hd : Disjoint S.offDiag Sᶜ.offDiag := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ hx hy
    simp only [mem_offDiag, mem_compl] at hx hy
    exact hy.1 hx.1
  have : S.offDiag ∪ Sᶜ.offDiag ⊆
      (univ : Finset W).offDiag.filter fun q => f S ∈ vis f q.1 q.2 := by
    rintro ⟨x, y⟩ hq
    simp only [mem_union, mem_offDiag, mem_compl, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨by tauto, ?_⟩
    simp only [vis, mem_image, mem_filter, mem_proper]
    exact ⟨S, ⟨⟨h0, h1⟩, by tauto⟩, rfl⟩
  calc _ = (S.offDiag ∪ Sᶜ.offDiag).card := by
        rw [card_union_of_disjoint hd, offDiag_card, offDiag_card, card_compl,
          Nat.mul_sub_one, Nat.mul_sub_one]
    _ ≤ _ := card_le_card this

end ArStar
