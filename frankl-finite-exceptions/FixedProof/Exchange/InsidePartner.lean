module

public import FixedProof.Exchange.Partner
public import FixedProof.Exchange.Deletion
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! The partner experiment on the inside side and the identity for a deletion. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
variable {m N : ℕ}

private theorem admissible_swap {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (w : Orders m N) :
    (Equiv.prodComm _ _ w) ∈ admissibleOrders L B E K Y X ↔
      w ∈ admissibleOrders B L K E X Y := by
  change w.swap ∈ admissibleOrders L B E K Y X ↔ _
  simp only [admissibleOrders, mem_filter, mem_univ, true_and, inside, outside, Prod.fst_swap,
    Prod.snd_swap, sub_neg_eq_add, and_comm]

theorem expect_admissible_swap {B L : ℕ} {K E : ℤ} (X : Finset (Fin m)) (Y : Finset (Fin N))
    (T : Orders m N → ℝ) :
    (𝔼 w ∈ admissibleOrders L B E K Y X, T w.swap) =
      𝔼 w ∈ admissibleOrders B L K E X Y, T w := by
  let e : Orders m N ≃ Orders N m := Equiv.prodComm _ _
  have image : (admissibleOrders B L K E X Y).image e = admissibleOrders L B E K Y X := by
    ext w
    constructor
    · rintro h
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      exact (admissible_swap v).2 hv
    · intro h
      refine mem_image.2 ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      exact (admissible_swap (e.symm w)).1 (by change e (e.symm w) ∈ _; rwa [e.apply_symm_apply])
  rw [← image, expect_image e.injective.injOn]
  rfl

theorem inside_mean {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card < (Xᶜ).card)
    (T : Orders m N → ℝ) :
    (𝔼 x : ↥Xᶜ, 𝔼 w ∈ admissibleOrders B L K E (insert (x : Fin m) X) Y, T w) =
      𝔼 w ∈ admissibleOrders B L K E X Y, T w := by
  have hne' : (admissibleOrders L B E K Y X).Nonempty :=
    ⟨hne.choose.swap, (admissible_swap hne.choose).2 hne.choose_spec⟩
  have h := (partner_addition hne' hroom (fun w => T w.swap)).1
  dsimp only at h
  simp_rw [expect_admissible_swap] at h
  rw [expect_sub_distrib] at h
  have : Nonempty ↥Xᶜ := by
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_le _ |>.trans_lt hroom)
    exact ⟨⟨x, hx⟩⟩
  simpa only [Fintype.expect_const, sub_eq_zero] using h

theorem inside_mean_field {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card < (Xᶜ).card)
    (f : Test m N) :
    (𝔼 x : ↥Xᶜ, partner r B L K E f (insert (x : Fin m) X) Y) =
      partner r B L K E f X Y := by
  have e := inside_mean hne hroom (fun w => (cutoff B L K E f w : ℝ))
  change (𝔼 x : ↥Xᶜ, -((r : ℝ) - 1) *
      (𝔼 w ∈ admissibleOrders B L K E (insert (x : Fin m) X) Y, (cutoff B L K E f w : ℝ))) =
    -((r : ℝ) - 1) * (𝔼 w ∈ admissibleOrders B L K E X Y, (cutoff B L K E f w : ℝ))
  rw [← mul_expect, e]

/-- Real averages over the elements of a finset can be expressed as averages over its subtype. -/
theorem expect_subtype_value {α : Type*} (S : Finset α) (f : α → ℝ) :
    (𝔼 x : ↥S, f x) = 𝔼 x ∈ S, f x := by
  have img : (univ : Finset ↥S).image (Subtype.val : ↥S → α) = S := by
    ext x
    simp
  calc
    _ = 𝔼 x ∈ (univ : Finset ↥S).image Subtype.val, f x :=
      (expect_image Subtype.val_injective.injOn).symm
    _ = _ := congrArg (fun V => 𝔼 x ∈ V, f x) img

theorem partner_deletion {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    {x : Fin m} (hx : x ∈ X) (hU : (Xᶜ).Nonempty)
    (hne : (admissibleOrders B L K E (X.erase x) Y).Nonempty)
    (hroom : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card < ((X.erase x)ᶜ).card)
    (f : Test m N) :
    partner r B L K E f (X.erase x) Y - partner r B L K E f X Y =
      ((Xᶜ).card : ℝ) / ((Xᶜ).card + 1) *
        ((𝔼 y ∈ Xᶜ, partner r B L K E f (insert y (X.erase x)) Y) - partner r B L K E f X Y) := by
  let g := fun y => partner r B L K E f (insert y (X.erase x)) Y
  have eq := inside_mean_field (r := r) hne hroom f
  change (𝔼 y : ↥(X.erase x)ᶜ, g (y : Fin m)) = _ at eq
  rw [expect_subtype_value ((X.erase x)ᶜ) g] at eq
  have pools : (X.erase x)ᶜ = insert x Xᶜ := by
    ext y
    simp only [mem_compl, mem_erase, not_and_or, not_not, mem_insert]
  have gx : g x = partner r B L K E f X Y := by
    dsimp [g]
    rw [insert_erase hx]
  rw [pools] at eq
  change (𝔼 y ∈ insert x Xᶜ, g y) = _ at eq
  rw [← eq, ← gx, deletion_identity Xᶜ x (by simpa using hx) hU]

end Exchange
