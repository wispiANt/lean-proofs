module

public import FixedProof.Exchange.PrefixPartner
public import FixedProof.Scores.Orders

@[expose] public section

/-! The partner layer observed under terminal avoidance is uniform on
the slice disjoint from the forbidden row. -/

open Finset
open scoped BigOperators Classical

namespace Exchange

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_perm_pair_image {X Y X' Y' : Finset α}
    (hx : X.card = X'.card) (hy : Y.card = Y'.card)
    (hi : (X ∩ Y).card = (X' ∩ Y').card) :
    ∃ s : Equiv.Perm α, X.image s = X' ∧ Y.image s = Y' := by
  classical
  let U : Finset α := univ
  obtain ⟨s, hs⟩ := Last.exists_perm_pair (U := U) (subset_univ X) (subset_univ Y)
    (subset_univ X') (subset_univ Y') hx hy hi
  let e : ↥U ≃ α := Equiv.subtypeUnivEquiv (fun a : α => mem_univ a)
  let p := e.symm.trans (s.trans e)
  have e₁ : ∀ a : α, p a ∈ X' ↔ a ∈ X := fun a => (hs (e.symm a)).1
  have e₂ : ∀ a : α, p a ∈ Y' ↔ a ∈ Y := fun a => (hs (e.symm a)).2
  have img {D D' : Finset α} (h : ∀ a, p a ∈ D' ↔ a ∈ D) : D.image p = D' := by
    ext x
    rw [mem_image]
    exact ⟨fun ⟨a, ha, ea⟩ => ea ▸ (h a).2 ha,
      fun hx => ⟨p.symm x, (h _).1 (by simpa only [p.apply_symm_apply] using hx), p.apply_symm_apply x⟩⟩
  exact ⟨p, img e₁, img e₂⟩

noncomputable def avoidOrders (X P : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun w => Disjoint X (P.image w)

theorem image_perm_mul (s w : Equiv.Perm α) (P : Finset α) :
    P.image (s * w) = (P.image w).image s := by
  rw [image_image]
  rfl

theorem expect_avoidOrders (X P Q : Finset α) (hQ : Q ⊆ P) (hP : P.card ≤ Xᶜ.card)
    (F : Finset α → ℝ) :
    (𝔼 w ∈ avoidOrders X P, F (Q.image w)) =
      Last.Lev.dis (univ : Finset α) Q.card F X := by
  rw [Last.Lev.dis_apply, ← compl_eq_univ_sdiff]
  let U := avoidOrders X P
  let V := powersetCard Q.card Xᶜ
  let obs := fun w : Equiv.Perm α => Q.image w
  have into (w) (hw : w ∈ U) : obs w ∈ V := by
    have h := (mem_filter.1 hw).2
    exact mem_powersetCard.2
      ⟨fun x hx => mem_compl.2 fun hx' => disjoint_left.1 h hx' (image_subset_image hQ hx),
        card_image_of_injective _ w.injective⟩
  obtain ⟨P', hP', hcard⟩ := exists_subset_card_eq hP
  obtain ⟨w₀, hw₀⟩ := exists_perm_image hcard.symm
  have w₀mem : w₀ ∈ U := mem_filter.2 ⟨mem_univ _, by
    rw [hw₀]
    exact disjoint_left.2 fun x hx hp => mem_compl.1 (hP' hp) hx⟩
  let Y₀ := obs w₀
  have y₀mem : Y₀ ∈ V := into w₀ w₀mem
  let q := (U.filter fun w => obs w = Y₀).card
  have hq : 0 < q := card_pos.2 ⟨w₀, mem_filter.2 ⟨w₀mem, rfl⟩⟩
  refine Last.Lev.expect_fiber obs into hq ?_ F
  intro Y hY
  obtain ⟨s, hsX, hsY⟩ := exists_perm_pair_image (X := X) (X' := X) (Y := Y₀) (Y' := Y)
    rfl ((mem_powersetCard.1 y₀mem).2.trans (mem_powersetCard.1 hY).2.symm) (by
      have vanish (Z : Finset α) (hZ : Z ∈ V) : X ∩ Z = ∅ :=
        disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx hz =>
          mem_compl.1 ((mem_powersetCard.1 hZ).1 hz) hx)
      rw [vanish _ y₀mem, vanish _ hY])
  let e := Equiv.mulLeft s
  have transport (w : Equiv.Perm α) :
      e w ∈ (U.filter fun v => obs v = Y) ↔ w ∈ (U.filter fun v => obs v = Y₀) := by
    have h₁ : Disjoint X (P.image (e w)) ↔ Disjoint X (P.image w) := by
      change Disjoint X (P.image (s * w)) ↔ _
      rw [image_perm_mul]
      calc
        _ ↔ Disjoint (X.image s) ((P.image w).image s) := by rw [hsX]
        _ ↔ _ := disjoint_image s.injective
    have h₂ : obs (e w) = Y ↔ obs w = Y₀ := by
      change Q.image (s * w) = Y ↔ _
      rw [image_perm_mul, ← hsY]
      exact (image_injective s.injective).eq_iff
    simp only [U, avoidOrders, mem_filter, mem_univ, true_and, h₁, h₂]
  have image_eq : (U.filter fun w => obs w = Y₀).image e = U.filter fun w => obs w = Y := by
    ext w
    rw [mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ (transport v).2 hv,
      fun hw => ⟨e.symm w, (transport _).1 (by simpa only [e.apply_symm_apply] using hw),
        e.apply_symm_apply w⟩⟩
  rw [← image_eq, card_image_of_injective _ e.injective]

theorem partner_layer {m N B L : ℕ} {K E l : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hl : -(B : ℤ) ≤ l) (hl' : l ≤ L)
    (hX : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card ≤ Xᶜ.card)
    (hY : (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card ≤ Yᶜ.card)
    (f : Finset (Fin m) → Finset (Fin N) → ℝ) :
    partnerAverage B L K E (fun w => f (inside K l w) (outside E l w)) X Y =
      Last.Lev.dis (univ : Finset (Fin m)) (orderPrefix (1 : Equiv.Perm (Fin m)) (K + l)).card
        (fun x => Last.Lev.dis (univ : Finset (Fin N)) (orderPrefix (1 : Equiv.Perm (Fin N)) (E - l)).card
          (f x) Y) X := by
  let P := orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)
  let Q := orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)
  let A := orderPrefix (1 : Equiv.Perm (Fin m)) (K + l)
  let C := orderPrefix (1 : Equiv.Perm (Fin N)) (E - l)
  have e : admissibleOrders B L K E X Y = avoidOrders X P ×ˢ avoidOrders Y Q := by
    ext w
    simp only [admissibleOrders, avoidOrders, mem_filter, mem_univ, true_and, mem_product]
    simp only [inside, outside, sub_neg_eq_add, P, Q]
    rw [orderPrefix_image w.1, orderPrefix_image w.2]
  unfold partnerAverage
  rw [e, expect_product]
  simp only [inside, outside]
  simp_rw [show ∀ w : Equiv.Perm (Fin m), orderPrefix w (K + l) = A.image w from fun w =>
    orderPrefix_image w _, show ∀ v : Equiv.Perm (Fin N), orderPrefix v (E - l) = C.image v from fun v =>
    orderPrefix_image v _]
  have ac : A ⊆ P := orderPrefix_mono _ (by omega)
  have cq : C ⊆ Q := orderPrefix_mono _ (by omega)
  simp_rw [expect_avoidOrders Y Q C cq hY]
  simpa only [Equiv.Perm.coe_one, image_id] using
    expect_avoidOrders X P A ac hX (fun x => Last.Lev.dis (univ : Finset (Fin N)) C.card (f x) Y)

end Exchange
