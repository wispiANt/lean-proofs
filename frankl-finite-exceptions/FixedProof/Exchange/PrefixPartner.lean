module

public import FixedProof.Exchange.PrefixCondition

@[expose] public section

/-! The two-prefix conditional expectation of a terminal partner average. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {m N : ℕ}

theorem admissible_nonempty {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hi : (orderPrefix 1 (K + L) : Finset (Fin m)).card ≤ Xᶜ.card)
    (ho : (orderPrefix 1 (E + B) : Finset (Fin N)).card ≤ Yᶜ.card) :
    (admissibleOrders B L K E X Y).Nonempty := by
  obtain ⟨P, hP, hcP⟩ := exists_subset_card_eq hi
  obtain ⟨Q, hQ, hcQ⟩ := exists_subset_card_eq ho
  obtain ⟨u, hu⟩ := exists_perm_image hcP.symm
  obtain ⟨v, hv⟩ := exists_perm_image hcQ.symm
  use (u, v)
  simp only [admissibleOrders, mem_filter, mem_univ, true_and]
  have e₁ : inside K L (u, v) = P := by
    simpa [inside, orderPrefix] using hu
  have e₂ : outside E (-(B : ℤ)) (u, v) = Q := by
    simpa [outside, orderPrefix, sub_neg_eq_add] using hv
  rw [e₁, e₂]
  exact ⟨disjoint_left.2 fun x hx hxP => (mem_compl.1 (hP hxP)) hx,
    disjoint_left.2 fun y hy hyQ => (mem_compl.1 (hQ hyQ)) hy⟩

noncomputable def partnerAverage (B L : ℕ) (K E : ℤ) (T : Orders m N → ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin N)) : ℝ :=
  𝔼 w ∈ admissibleOrders B L K E X Y, T w

theorem partner_eq_average (r B L : ℕ) (K E : ℤ) (f : Test m N)
    (X : Finset (Fin m)) (Y : Finset (Fin N)) :
    partner r B L K E f X Y =
      partnerAverage B L K E (fun w => -((r : ℝ) - 1) * (cutoff B L K E f w : ℝ)) X Y := by
  unfold partnerAverage
  rw [← mul_expect]
  rfl

private theorem outside_mean {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix 1 (E + B) : Finset (Fin N)).card < Yᶜ.card)
    (T : Orders m N → ℝ) :
    (𝔼 y ∈ Yᶜ, partnerAverage B L K E T X (insert y Y)) = partnerAverage B L K E T X Y := by
  have h := (partner_addition hne hroom T).1
  dsimp only at h
  have : Nonempty ↥Yᶜ := by
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.zero_le _ |>.trans_lt hroom)
    exact ⟨⟨y, hy⟩⟩
  rw [expect_sub_distrib, Fintype.expect_const, sub_eq_zero] at h
  exact (expect_subtype_value Yᶜ (fun y => partnerAverage B L K E T X (insert y Y))).symm.trans h

private theorem inside_mean' {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix 1 (K + L) : Finset (Fin m)).card < Xᶜ.card)
    (T : Orders m N → ℝ) :
    (𝔼 x ∈ Xᶜ, partnerAverage B L K E T (insert x X) Y) = partnerAverage B L K E T X Y :=
  (expect_subtype_value Xᶜ (fun x => partnerAverage B L K E T (insert x X) Y)).symm.trans
    (inside_mean hne hroom T)

theorem rectangle_room {B L : ℕ} {K E a b : ℤ} (w : Orders m N)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ K + L) (hb : b ≤ E + B)
    (hK : 2 * (K + L) < m) (hE : 2 * (E + B) < N) :
    (orderPrefix 1 (K + L) : Finset (Fin m)).card < (orderPrefix w.1 a)ᶜ.card ∧
      (orderPrefix 1 (E + B) : Finset (Fin N)).card < (orderPrefix w.2 b)ᶜ.card := by
  have ca := card_orderPrefix w.1 ha0 (show a ≤ m by omega)
  have cb := card_orderPrefix w.2 hb0 (show b ≤ N by omega)
  have cK := card_orderPrefix (1 : Equiv.Perm (Fin m)) (show 0 ≤ K + L by omega)
    (show K + L ≤ m by omega)
  have cE := card_orderPrefix (1 : Equiv.Perm (Fin N)) (show 0 ≤ E + B by omega)
    (show E + B ≤ N by omega)
  rw [card_compl, card_compl, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The partner average at any two prefixes is the projection of the
terminal partner average onto the information of those ordered prefixes. -/
theorem terminal_projection {B L : ℕ} {K E a b : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ K + L) (hb : b ≤ E + B)
    (hK : 2 * (K + L) < m) (hE : 2 * (E + B) < N) (T : Orders m N → ℝ) :
    ce (prefixH m N a b) (fun w : Orders m N => partnerAverage B L K E T
      (orderPrefix w.1 (K + L)) (orderPrefix w.2 (E + B))) =
      fun w : Orders m N => partnerAverage B L K E T (orderPrefix w.1 a) (orderPrefix w.2 b) := by
  let F := partnerAverage B L K E T
  let terminal := fun w : Orders m N => F (orderPrefix w.1 (K + L)) (orderPrefix w.2 (E + B))
  have ind (n : ℕ) : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a ≤ K + L → b ≤ E + B →
      (K + L - a + (E + B - b)).toNat = n →
      ce (prefixH m N a b) terminal = fun w => F (orderPrefix w.1 a) (orderPrefix w.2 b) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha0 hb0 ha hb hn
      have hposA : a < m := by omega
      have hposB : b < N := by omega
      let i : Fin m := ⟨a.toNat, by omega⟩
      let j : Fin N := ⟨b.toNat, by omega⟩
      have hi : (i.val : ℤ) = a := Int.toNat_of_nonneg ha0
      have hj : (j.val : ℤ) = b := Int.toNat_of_nonneg hb0
      by_cases ha' : a < K + L
      · have reduction := ih (K + L - (a + 1) + (E + B - b)).toNat (by omega)
          (a + 1) b (by omega) hb0 (by omega) hb rfl
        rw [← ce_ce (prefixH_anti (m := m) (N := N) (show a ≤ a + 1 by omega) (le_refl b)), reduction]
        funext w
        have room := rectangle_room w ha0 hb0 ha hb hK hE
        have hn := admissible_nonempty room.1.le room.2.le
        exact (prefix_next_inside a b w i j hi (by rw [← hj]; exact orderPrefix_notMem _ _) F).trans
          (inside_mean' hn room.1 T)
      · by_cases hb' : b < E + B
        · have reduction := ih (K + L - a + (E + B - (b + 1))).toNat (by omega)
            a (b + 1) ha0 (by omega) ha (by omega) rfl
          rw [← ce_ce (prefixH_anti (m := m) (N := N) (le_refl a) (show b ≤ b + 1 by omega)), reduction]
          funext w
          have room := rectangle_room w ha0 hb0 ha hb hK hE
          have hn := admissible_nonempty room.1.le room.2.le
          exact (prefix_next_outside a b w i j (by rw [← hi]; exact orderPrefix_notMem _ _) hj F).trans
            (outside_mean hn room.2 T)
        · have ea : a = K + L := by omega
          have eb : b = E + B := by omega
          rw [ea, eb]
          exact ce_of_meas (prefix_meas _ _ F)
  exact ind _ a b ha0 hb0 ha hb rfl

end Exchange
