module

public import FixedProof.Scores.CrossB

@[expose] public section

open Finset
open scoped BigOperators

namespace Last
open Lev

/-- A prefix contained in a larger disjoint prefix is uniform on the
complement of the forbidden labels. This compares the two conventions for
the partner experiment used by Proposition 60 and the log-free Lemma 45. -/
theorem expect_disjoint_prefix {α : Type*} [DecidableEq α] {U X : Finset α}
    (hX : X ⊆ U) {P Q : Finset (Fin U.card)} (hPQ : P ⊆ Q)
    (w₀ : Od U) (hw₀ : Disjoint X (w₀.im Q)) (g : Finset α → ℝ) :
    (𝔼 w ∈ (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im Q)), g (w.im P)) =
      𝔼 Y ∈ (U \ X).powersetCard P.card, g Y := by
  classical
  let allowed := (univ : Finset (Od U)).filter fun w => Disjoint X (w.im Q)
  have sub {w : Od U} (hw : Disjoint X (w.im Q)) : w.im P ⊆ U \ X := by
    intro y hy
    exact mem_sdiff.mpr ⟨w.im_sub P hy, fun hyX =>
      (disjoint_left.mp hw) hyX (image_subset_image hPQ hy)⟩
  have mem0 : w₀ ∈ allowed := mem_filter.mpr ⟨mem_univ _, hw₀⟩
  refine expect_fiber (U := allowed) (V := (U \ X).powersetCard P.card)
    (fun w => w.im P) (fun w hw => mem_powersetCard.mpr ⟨sub (mem_filter.mp hw).2, w.card_im P⟩)
    (q := (allowed.filter fun w => w.im P = w₀.im P).card)
    (card_pos.mpr ⟨w₀, mem_filter.mpr ⟨mem0, rfl⟩⟩) ?_ g
  intro Y hY
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hY
  have hY' : Y ⊆ U := hsub.trans sdiff_subset
  have hYP : (Y ∩ X).card = (w₀.im P ∩ X).card := by
    have dY : Disjoint Y X := disjoint_left.mpr fun _ hy hx => (mem_sdiff.mp (hsub hy)).2 hx
    have dP : Disjoint (w₀.im P) X :=
      disjoint_left.mpr fun _ hy hx => (mem_sdiff.mp (sub hw₀ hy)).2 hx
    simp only [disjoint_iff_inter_eq_empty.mp dY, disjoint_iff_inter_eq_empty.mp dP]
  obtain ⟨e, moves⟩ := exists_perm_pair (U := U) (X := w₀.im P) (Y := X)
    (X' := Y) (Y' := X) (w₀.im_sub P) hX hY' hX (by rw [w₀.card_im, hcard])
    rfl hYP.symm
  have preserved (w : Od U) : Disjoint X (Od.im (w.trans e) Q) ↔ Disjoint X (w.im Q) := by
    simp only [disjoint_left]
    constructor
    · intro h x hx hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      exact h ((moves (w i)).2.mpr hx) (mem_image.mpr ⟨i, hi, rfl⟩)
    · intro h x hx hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      exact h ((moves (w i)).2.mp hx) (mem_image.mpr ⟨i, hi, rfl⟩)
  symm
  refine card_bij (fun w _ => w.trans e) ?_ ?_ ?_
  · intro w hw
    have hm := mem_filter.mp hw
    have hw' : Disjoint X (w.im Q) := (mem_filter.mp hm.1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (preserved w).mpr hw'⟩,
      im_trans w e hY' (fun a => by rw [hm.2]; exact (moves a).1)⟩
  · intro w _ w' _ h
    ext i
    have := congrArg (fun f : Od U => e.symm (f i)) h
    simpa using this
  · intro w hw
    have hm := mem_filter.mp hw
    have hw' : Disjoint X (w.im Q) := (mem_filter.mp hm.1).2
    have comp : (w.trans e.symm).trans e = w := by ext i; simp
    refine ⟨w.trans e.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, comp⟩
    · exact (preserved (w.trans e.symm)).mp (by rwa [comp])
    · refine im_trans w e.symm (w₀.im_sub P) fun a => ?_
      rw [hm.2, ← (moves (e.symm a)).1, Equiv.apply_symm_apply]

/-- The two sides of a partner chain remain independent when each larger
prefix is required to avoid its own forbidden labels. This identifies the
law of each layer in the two partner constructions. -/
theorem expect_disjoint_prefix_pair {α : Type*} [DecidableEq α]
    {U V X Y : Finset α} (hX : X ⊆ U) (hY : Y ⊆ V)
    {P Q : Finset (Fin U.card)} (hPQ : P ⊆ Q)
    {P' Q' : Finset (Fin V.card)} (hPQ' : P' ⊆ Q')
    (w₀ : Od U) (hw₀ : Disjoint X (w₀.im Q))
    (w₀' : Od V) (hw₀' : Disjoint Y (w₀'.im Q'))
    (A : Finset (Fin (U \ X).card)) (hA : A.card = P.card)
    (A' : Finset (Fin (V \ Y).card)) (hA' : A'.card = P'.card)
    (g : Finset α → Finset α → ℝ) :
    (𝔼 w ∈ (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im Q)),
      𝔼 w' ∈ (univ : Finset (Od V)).filter (fun w' => Disjoint Y (w'.im Q')),
        g (w.im P) (w'.im P')) =
      𝔼 w : Od (U \ X), 𝔼 w' : Od (V \ Y), g (w.im A) (w'.im A') := by
  have replace_right (S : Finset α) :
      (𝔼 w' ∈ (univ : Finset (Od V)).filter (fun w' => Disjoint Y (w'.im Q')),
        g S (w'.im P')) =
        𝔼 w' : Od (V \ Y), g S (w'.im A') := by
    rw [expect_disjoint_prefix hY hPQ' w₀' hw₀', expect_im, hA']
  simp_rw [replace_right]
  let G := fun S => 𝔼 w' : Od (V \ Y), g S (w'.im A')
  change (𝔼 w ∈ (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im Q)), G (w.im P)) =
    𝔼 w : Od (U \ X), G (w.im A)
  rw [expect_disjoint_prefix hX hPQ w₀ hw₀ G, expect_im A G, hA]

/-- Conditional full-order sampling and order sampling on the complements
give the same mean partner cutoff, provided the ranks fit on the sides. -/
theorem expect_cut_of_disjoint_prefix {α : Type*} [DecidableEq α]
    {U V X Y : Finset α} (hX : X ⊆ U) (hY : Y ⊆ V)
    (B L K E : ℤ) (f : ℤ → Finset α → Finset α → Prop)
    (w₀ : Od U) (hw₀ : Disjoint X (w₀.im (pI U K L)))
    (w₀' : Od V) (hw₀' : Disjoint Y (w₀'.im (pO V E (-B))))
    (hi : ∀ j ∈ Ioc (-B) L, (pI (U \ X) K j).card = (pI U K j).card)
    (ho : ∀ j ∈ Ioc (-B) L, (pO (V \ Y) E j).card = (pO V E j).card) :
    (𝔼 w ∈ (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im (pI U K L))),
      𝔼 w' ∈ (univ : Finset (Od V)).filter (fun w' => Disjoint Y (w'.im (pO V E (-B)))),
        (co f K E B L w w' : ℝ)) =
      E2 (U \ X) (V \ Y) (fun w w' => (co f K E B L w w' : ℝ)) := by
  let allowed₁ := (univ : Finset (Od U)).filter (fun w => Disjoint X (w.im (pI U K L)))
  let allowed₂ := (univ : Finset (Od V)).filter (fun w => Disjoint Y (w.im (pO V E (-B))))
  have A₁ : allowed₁.Nonempty := ⟨w₀, mem_filter.mpr ⟨mem_univ _, hw₀⟩⟩
  have A₂ : allowed₂.Nonempty := ⟨w₀', mem_filter.mpr ⟨mem_univ _, hw₀'⟩⟩
  change (𝔼 w ∈ allowed₁, 𝔼 w' ∈ allowed₂, (co f K E B L w w' : ℝ)) = _
  simp_rw [E2, co, cut_cast, expect_add_distrib, expect_const A₁, expect_const A₂,
    Fintype.expect_const, expect_sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h₁ : pI U K j ⊆ pI U K L := by
    have h := (mem_Ioc.mp hj).2
    intro i hi₀
    simp only [pI, iv, mem_filter, mem_univ, true_and] at hi₀ ⊢
    exact ⟨hi₀.1, hi₀.2.trans_le (by omega)⟩
  have h₂ : pO V E j ⊆ pO V E (-B) := by
    have h := (mem_Ioc.mp hj).1
    intro i hi₀
    simp only [pO, iv, mem_filter, mem_univ, true_and] at hi₀ ⊢
    exact ⟨hi₀.1, hi₀.2.trans_le (sub_le_sub_left h.le E)⟩
  exact expect_disjoint_prefix_pair hX hY h₁ h₂ w₀ hw₀ w₀' hw₀' _ (hi j hj)
    _ (ho j hj) (fun A A' => ii (f j A A'))

end Last
