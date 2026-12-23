module

public import ArStar.Small

@[expose] public section

/-! The bound for `r = 9`. -/

namespace ArStar

open Finset

/-- Two colours on the points, deficiency at least 9. -/
def sd9b : SD where
  D := 36960
  wk := 2910600
  g := 5/8
  pd := [(2, 3, 317520), (2, 4, 727650), (3, 3, 970200)]
  pn := [(2, 4, 423360)]
  z0 := [0, 0, 1/22, 1/16, 3/88, 0]
  z1 := [0, 0, 1/22]
  y := [0, 0, 1680, 2310]

/-- One colour on the points, or two colours and deficiency at most 8. -/
def sd9c : SD where
  D := 36960
  wk := 3625020
  g := 137/176
  pd := [(2, 4, 429975), (3, 3, 573300)]
  pn := [(2, 4, 423360)]
  z0 := [0, 0, 1/22, 13/352, 0, 0]
  z1 := [0, 0, 1/22]
  y := [0, 0, 1680, 1365]

/-- Three colours on the points. -/
def sd9d : SD where
  D := 36960
  wk := 3104640
  g := 2/3
  pd := [(2, 4, 623700), (3, 3, 831600)]
  pn := [(2, 4, 423360)]
  z0 := [0, 0, 1/22, 3/56, 0, 0]
  z1 := [0, 0, 1/22]
  y := [0, 0, 1680, 1980]

/-- The case near a star. -/
def sd9e : SD where
  D := 36960
  wk := 3942540
  g := 149/176
  pd := [(2, 4, 429975), (3, 3, 573300)]
  pn := [(2, 4, 423360)]
  z0 := [0, 0, 1/22, 13/352, 0, 0]
  z1 := [0, 0, 1/22]
  y := [0, 0, 1680, 1365]

/-- Four to six colours on the points. -/
def sd9f : SD where
  D := 36960
  wk := 3104640
  g := 2/3
  pd := []
  pn := []
  z0 := [0, 0, 0, 0, 0, 0]
  z1 := [0, 0, 0]
  y := [0, 0, 0, 0]

/-- At least seven colours on the points. -/
def sd9g : SD where
  D := 36960
  wk := 776160
  g := 1/6
  pd := []
  pn := []
  z0 := [0, 0, 0, 0, 0, 0]
  z1 := [0, 0, 0]
  y := [0, 0, 0, 0]

/-- On nine points with two singleton colours and deficiency b ≤ 8, at most 17 pairs have colours in L2. -/
theorem low_pairs {f : Finset (Fin (2 * 4 + 1)) → ℕ} {R : ℕ → Finset (Fin (2 * 4 + 1))}
    {v : Fin (2 * 4 + 1)} {b : ℕ} {F : Finset (Finset (Fin (2 * 4 + 1)))} {T L1 L2 : Finset ℕ}
    (C : Conf 4 f R v b F T L1 L2) (hL : L1.card = 2) (hb : b ≤ 8) :
    ((powersetCard 2 (univ : Finset (Fin (2 * 4 + 1)))).filter fun D => f D ∈ L2).card ≤ 17 := by
  classical
  have hW : Fintype.card (Fin (2 * 4 + 1)) = 9 := Fintype.card_fin _
  have hF1 : ∀ S ∈ F, S.card = 4 := fun S hS => (C.hF S hS).1
  have hN : 48 ≤ F.card := by
    have := C.hb; have : (2 * 4).choose (4 - 1) = 56 := by decide
    omega
  -- the two classes
  obtain ⟨α, β, hαβ, hL1⟩ := card_eq_two.1 hL
  have key : ∀ α β : ℕ, α ≠ β → L1 = {α, β} → 4 < ((univ : Finset (Fin (2 * 4 + 1))).filter fun x => f {x} = α).card →
      ((powersetCard 2 (univ : Finset (Fin (2 * 4 + 1)))).filter fun D => f D ∈ L2).card ≤ 17 := by
    clear hL1 hαβ α β
    intro α β hαβ hL1 hA4
    set A := (univ : Finset (Fin (2 * 4 + 1))).filter fun x => f {x} = α with hA
    have hAc : ∀ x, x ∈ Aᶜ ↔ f {x} = β := by
      intro x
      have h := C.h1' x
      rw [hL1, mem_insert, mem_singleton] at h
      simp only [hA, mem_compl, mem_filter, mem_univ, true_and]
      constructor
      · intro h'; tauto
      · intro h' h''; exact hαβ (h''.symm.trans h')
    have hAm : ∀ x, x ∈ A ↔ f {x} = α := by intro x; simp [hA]
    have hcard : A.card + Aᶜ.card = 9 := by rw [card_add_card_compl, hW]
    set Lp := (powersetCard 2 (univ : Finset (Fin (2 * 4 + 1)))).filter fun D => f D ∈ L2 with hLp
    have hmix : ∀ x ∈ A, ∀ y ∈ Aᶜ, f {x, y} ∈ L1 := fun x hx y hy =>
      C.mixed (by norm_num) (by rw [(hAm x).1 hx, (hAc y).1 hy]; exact hαβ)
    -- low pairs are inside a class
    have hin : Lp ⊆ powersetCard 2 A ∪ powersetCard 2 Aᶜ := by
      intro D hD
      obtain ⟨h1, h2⟩ := mem_filter.1 hD
      have h3 := (mem_powersetCard.1 h1).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h3
      rw [mem_union, mem_powersetCard, mem_powersetCard]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · left; refine ⟨?_, h3⟩; intro z hz; rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · exact (C.disj12 (hmix x hx y (mem_compl.2 hy)) h2).elim
      · rw [pair_comm] at h2; exact (C.disj12 (hmix y hy x (mem_compl.2 hx)) h2).elim
      · right; refine ⟨?_, h3⟩; intro z hz; rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact mem_compl.2 (by assumption)
    -- three points of a top set whose colours differ from the colour of the fourth
    have hthree : ∀ S ∈ F, ∀ w ∈ S, (∀ z ∈ S.erase w, f {z} ≠ f {w}) →
        ∀ D ∈ powersetCard 2 (S.erase w), D ∉ Lp := by
      intro S hS w hwS hSA D hD hDL
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hD
      have h3 : (S.erase w \ D).card = 1 := by
        rw [card_sdiff_of_subset h1, card_erase_of_mem hwS, hF1 S hS, h2]
      obtain ⟨z, hz⟩ := card_eq_one.1 h3
      have hz' : z ∈ S.erase w \ D := by rw [hz]; exact mem_singleton_self z
      have h4 : S \ D = {z, w} := by
        ext t
        have ht : t ∈ S.erase w \ D ↔ t = z := by rw [hz, mem_singleton]
        rw [mem_sdiff, mem_erase] at ht
        have hwD : w ∉ D := fun h => (mem_erase.1 (h1 h)).1 rfl
        rw [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨a1, a2⟩
          by_cases a3 : t = w
          · exact Or.inr a3
          · exact Or.inl (ht.1 ⟨⟨a3, a1⟩, a2⟩)
        · rintro (a1 | rfl)
          · obtain ⟨⟨-, a2⟩, a3⟩ := ht.2 a1; exact ⟨a2, a3⟩
          · exact ⟨hwS, hwD⟩
      have h5 := C.split_top (by norm_num) hS (h1.trans (erase_subset _ _)) (by omega) (by omega)
      rw [h4] at h5
      have h6 := C.mixed (by norm_num) (hSA z (mem_sdiff.1 hz').1)
      rw [← h5] at h6
      exact C.disj12 h6 (mem_filter.1 hDL).2
    have hne' : ∀ x ∈ A, ∀ y ∈ Aᶜ, f {x} ≠ f {y} := fun x hx y hy => by
      rw [(hAm x).1 hx, (hAc y).1 hy]; exact hαβ
    -- many such sets give many pairs which are not low
    have hshadow : ∀ w ∈ Aᶜ, ∀ m, m ≤ (F.filter fun S => w ∈ S ∧ S.erase w ⊆ A).card →
        ∃ Nl ⊆ powersetCard 2 A, ksh (2 * 4 + 1) 3 m ≤ Nl.card ∧ Disjoint Lp Nl := by
      intro w hwA m hm
      set G1 := F.filter fun S => w ∈ S ∧ S.erase w ⊆ A with hG1
      refine ⟨(powersetCard 2 A).filter fun D => ∃ S ∈ G1, D ⊆ S.erase w, filter_subset _ _, ?_, ?_⟩
      · refine ksh_le (n := 2 * 4 + 1) (by omega) 3 m (Fin (2 * 4 + 1)) hW (G1.image fun S => S.erase w) _
          ?_ ?_ ?_
        · intro E hE
          obtain ⟨S, hS, rfl⟩ := mem_image.1 hE
          obtain ⟨a1, a2, a3⟩ := mem_filter.1 hS
          rw [card_erase_of_mem a2, hF1 S a1]
        · intro E hE x hx
          obtain ⟨S, hS, rfl⟩ := mem_image.1 hE
          obtain ⟨a1, a2, a3⟩ := mem_filter.1 hS
          refine mem_filter.2 ⟨mem_powersetCard.2 ⟨(erase_subset _ _).trans a3, ?_⟩, S, hS, erase_subset _ _⟩
          rw [card_erase_of_mem hx, card_erase_of_mem a2, hF1 S a1]
        · rw [card_image_of_injOn]
          · exact hm
          · intro S hS S' hS' h
            have h' : S.erase w = S'.erase w := h
            rw [← insert_erase (mem_filter.1 hS).2.1, h', insert_erase (mem_filter.1 hS').2.1]
      · rw [Finset.disjoint_left]; intro D hD hD'
        obtain ⟨a1, S, hS, a2⟩ := mem_filter.1 hD'
        obtain ⟨a3, a4, a5⟩ := mem_filter.1 hS
        exact hthree S a3 w a4 (fun z hz => hne' z (a5 hz) w hwA) D
          (mem_powersetCard.2 ⟨a2, (mem_powersetCard.1 a1).2⟩) hD
    have hcount : ∀ Nl ⊆ powersetCard 2 A, Disjoint Lp Nl →
        Lp.card + Nl.card ≤ A.card.choose 2 + Aᶜ.card.choose 2 := by
      intro Nl h1 h2
      have h := (card_le_card (union_subset hin (h1.trans subset_union_left))).trans (card_union_le _ _)
      rwa [card_union_of_disjoint h2, card_powersetCard, card_powersetCard] at h
    rcases Nat.lt_or_ge Aᶜ.card 3 with hc | hc
    · have hne : Aᶜ.Nonempty := by
        have : β ∈ L1 := by rw [hL1]; simp
        obtain ⟨h1, h2⟩ := C.h1 β this
        obtain ⟨x, hx⟩ := card_eq_one.1 h2
        exact ⟨x, (hAc x).2 (by rw [← hx, (C.hR β h1).2.2.1])⟩
      have hp := card_pos.2 hne
      obtain h1 | h2 : Aᶜ.card = 1 ∨ Aᶜ.card = 2 := by omega
      · -- one point outside
        obtain ⟨w, hw⟩ := card_eq_one.1 h1
        have hwA : w ∈ Aᶜ := by rw [hw]; simp
        have hA8 : A.card = 8 := by omega
        have hsub : ∀ S : Finset (Fin (2 * 4 + 1)), w ∉ S → S ⊆ A := by
          intro S h t ht
          by_contra h'
          have : t ∈ Aᶜ := mem_compl.2 h'
          rw [hw, mem_singleton] at this; subst this; exact h ht
        let G0 := F.filter fun S => w ∉ S
        let G1 := F.filter fun S => w ∈ S
        have hsplit : G1.card + G0.card = F.card := card_filter_add_card_filter_not _
        have hG0 : G0.card + G0.card ≤ 70 := by
          have e1 : (G0.image fun S => A \ S).card = G0.card := by
            refine card_image_of_injOn fun S hS S' hS' h => ?_
            have a1 := hsub S (mem_filter.1 hS).2
            have a2 := hsub S' (mem_filter.1 hS').2
            rw [← Finset.sdiff_sdiff_eq_self a1, h, Finset.sdiff_sdiff_eq_self a2]
          have e2 : Disjoint G0 (G0.image fun S => A \ S) := by
            rw [Finset.disjoint_left]; intro S hS hS'
            obtain ⟨S', h1, h2⟩ := mem_image.1 hS'
            refine C.hint S (mem_filter.1 hS).1 S' (mem_filter.1 h1).1 ?_
            rw [← h2]; exact sdiff_disjoint
          have e3 : G0 ∪ (G0.image fun S => A \ S) ⊆ powersetCard 4 A := by
            intro S hS
            rw [mem_powersetCard]
            rcases mem_union.1 hS with h | h
            · exact ⟨hsub S (mem_filter.1 h).2, hF1 S (mem_filter.1 h).1⟩
            · obtain ⟨S', h1, rfl⟩ := mem_image.1 h
              refine ⟨sdiff_subset, ?_⟩
              rw [card_sdiff_of_subset (hsub S' (mem_filter.1 h1).2), hA8, hF1 S' (mem_filter.1 h1).1]
          have e4 := card_le_card e3
          rw [card_union_of_disjoint e2, e1, card_powersetCard, hA8] at e4
          exact e4.trans (by decide)
        have hG1 : G1 ⊆ F.filter fun S => w ∈ S ∧ S.erase w ⊆ A := by
          intro S hS
          obtain ⟨a1, a2⟩ := mem_filter.1 hS
          exact mem_filter.2 ⟨a1, a2, hsub _ (by simp)⟩
        have hG1' := card_le_card hG1
        obtain ⟨Nl, b1, b2, b3⟩ := hshadow w hwA 13 (by omega)
        have h13 : 13 ≤ ksh (2 * 4 + 1) 3 13 := by decide +kernel
        have h := hcount Nl b1 b3
        rw [hA8, h1] at h
        have : Nat.choose 8 2 = 28 := by decide
        have : Nat.choose 1 2 = 0 := by decide
        omega
      · -- two points outside
        have hA7 : A.card = 7 := by omega
        obtain ⟨w, w', hww, hw⟩ := card_eq_two.1 h2
        have hwA : w ∈ Aᶜ := by rw [hw]; simp
        have hwA' : w' ∈ Aᶜ := by rw [hw]; simp
        have hsub : ∀ S : Finset (Fin (2 * 4 + 1)), w ∉ S → w' ∉ S → S ⊆ A := by
          intro S h h' t ht
          by_contra h''
          have : t ∈ Aᶜ := mem_compl.2 h''
          rw [hw, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact h ht
          · exact h' ht
        -- the sets which contain exactly one of the two points
        let F1 := F.filter fun S => ¬ (w ∈ S ↔ w' ∈ S)
        let F0 := F.filter fun S => (w ∈ S ↔ w' ∈ S)
        have hF01 : F0.card + F1.card = F.card := card_filter_add_card_filter_not _
        have h35' : F0.card ≤ 35 := by
          have hboth : ∀ S ∈ F0, (w ∈ S ↔ w' ∈ S) := fun S hS => (mem_filter.1 hS).2
          have hFF : ∀ S ∈ F0, S ∈ F := fun S hS => (mem_filter.1 hS).1
          let G0 := F0.filter fun S => w ∉ S
          let G1 := F0.filter fun S => w ∈ S
          have hsplit : G1.card + G0.card = F0.card := card_filter_add_card_filter_not _
          let Sh := (powersetCard 4 A).filter fun D => ∃ S ∈ G1, Disjoint D S
          have hSh := ksh_le (n := 2 * 4 + 1) (by omega) 5 G1.card (Fin (2 * 4 + 1)) hW (G1.image compl) Sh
            (by
              intro E hE
              obtain ⟨S, hS, rfl⟩ := mem_image.1 hE
              rw [card_compl, hW, hF1 S (hFF S (mem_filter.1 hS).1)])
            (by
              intro E hE x hx
              obtain ⟨S, hS, rfl⟩ := mem_image.1 hE
              obtain ⟨a1, a2⟩ := mem_filter.1 hS
              refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, S, hS, ?_⟩
              · refine hsub _ ?_ ?_
                · intro h; exact (mem_compl.1 (mem_of_mem_erase h)) a2
                · intro h; exact (mem_compl.1 (mem_of_mem_erase h)) ((hboth S a1).1 a2)
              · rw [card_erase_of_mem hx, card_compl, hW, hF1 S (hFF S a1)]
              · exact disjoint_compl_left.mono_left (erase_subset _ _))
            (by rw [card_image_of_injective _ compl_injective])
          have hdis : Disjoint G0 Sh := by
            rw [Finset.disjoint_left]; intro D hD hD'
            obtain ⟨-, S, hS, a2⟩ := mem_filter.1 hD'
            exact C.hint D (hFF D (mem_filter.1 hD).1) S (hFF S (mem_filter.1 hS).1) a2
          have hs2 : G0 ∪ Sh ⊆ powersetCard 4 A := by
            refine union_subset (fun D hD => ?_) (filter_subset _ _)
            obtain ⟨a1, a2⟩ := mem_filter.1 hD
            exact mem_powersetCard.2 ⟨hsub D a2 (fun h => a2 ((hboth D a1).2 h)), hF1 D (hFF D a1)⟩
          have h := card_le_card hs2
          rw [card_union_of_disjoint hdis, card_powersetCard, hA7] at h
          have h35 : Nat.choose 7 4 = 35 := by decide
          have hG1 : G1.card ≤ 56 := by
            have h1 := card_star (F := F) (k := 4) (by omega) hW hF1 w
            have h56 : (2 * 4).choose (4 - 1) = 56 := by decide
            have e : G1 ⊆ F.filter fun S => w ∈ S := by
              intro S hS
              obtain ⟨a1, a2⟩ := mem_filter.1 hS
              exact mem_filter.2 ⟨hFF S a1, a2⟩
            have := card_le_card e
            omega
          have hd : ∀ p ∈ range 57, p ≤ ksh (2 * 4 + 1) 5 p := by decide +kernel
          have := hd _ (mem_range.2 (Nat.lt_succ_of_le hG1))
          omega
        have hcov : F1 ⊆ (F.filter fun S => w ∈ S ∧ S.erase w ⊆ A) ∪
            (F.filter fun S => w' ∈ S ∧ S.erase w' ⊆ A) := by
          intro S hS
          obtain ⟨a1, a2⟩ := mem_filter.1 hS
          rw [mem_union, mem_filter, mem_filter]
          by_cases h : w ∈ S
          · have h' : w' ∉ S := fun h' => a2 ⟨fun _ => h', fun _ => h⟩
            exact Or.inl ⟨a1, h, hsub _ (by simp) (fun h'' => h' (mem_of_mem_erase h''))⟩
          · have h' : w' ∈ S := by by_contra h'; exact a2 ⟨fun h'' => absurd h'' h, fun h'' => absurd h'' h'⟩
            exact Or.inr ⟨a1, h', hsub _ (fun h'' => h (mem_of_mem_erase h'')) (by simp)⟩
        have hc2 := (card_le_card hcov).trans (card_union_le _ _)
        have h9 : 9 ≤ ksh (2 * 4 + 1) 3 7 := by decide +kernel
        obtain ⟨Nl, b1, b2, b3⟩ : ∃ Nl ⊆ powersetCard 2 A, ksh (2 * 4 + 1) 3 7 ≤ Nl.card ∧ Disjoint Lp Nl := by
          rcases Nat.lt_or_ge (F.filter fun S => w ∈ S ∧ S.erase w ⊆ A).card 7 with h | h
          · exact hshadow w' hwA' 7 (by omega)
          · exact hshadow w hwA 7 h
        have h := hcount Nl b1 b3
        rw [hA7, h2] at h
        have e2 : Nat.choose 7 2 = 21 := by decide
        have e3 : Nat.choose 2 2 = 1 := by decide
        omega
    · have h := (card_le_card hin).trans (card_union_le _ _)
      rw [card_powersetCard, card_powersetCard] at h
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ : (A.card = 5 ∧ Aᶜ.card = 4) ∨ (A.card = 6 ∧ Aᶜ.card = 3) := by omega
      · rw [h1, h2] at h; exact h.trans (by decide)
      · -- six and three
        rw [h1, h2] at h
        have e1 : Nat.choose 6 2 + Nat.choose 3 2 = 18 := by decide
        rw [e1] at h
        suffices hD : ∃ D ∈ powersetCard 2 A ∪ powersetCard 2 Aᶜ, D ∉ Lp by
          obtain ⟨D, hD1, hD2⟩ := hD
          have h3 := card_lt_card ((ssubset_iff_of_subset hin).2 ⟨D, hD1, hD2⟩)
          have h4 := card_union_le (powersetCard 2 A) (powersetCard 2 Aᶜ)
          rw [card_powersetCard, card_powersetCard, h1, h2, e1] at h4
          omega
        by_cases h31 : ∃ S ∈ F, ∃ w ∈ S, (∀ z ∈ S.erase w, f {z} ≠ f {w}) ∧ (S.erase w ⊆ A ∨ S.erase w ⊆ Aᶜ)
        · obtain ⟨S, hS, w, hwS, h3, h4⟩ := h31
          obtain ⟨D, hD⟩ : (powersetCard 2 (S.erase w)).Nonempty := by
            rw [powersetCard_nonempty, card_erase_of_mem hwS, hF1 S hS]; norm_num
          refine ⟨D, ?_, hthree S hS w hwS h3 D hD⟩
          rw [mem_union]
          rcases h4 with h4 | h4
          · exact Or.inl (powersetCard_mono h4 hD)
          · exact Or.inr (powersetCard_mono h4 hD)
        · exfalso
          push Not at h31
          have hpart : ∀ S : Finset (Fin (2 * 4 + 1)), (S ∩ A).card + (S ∩ Aᶜ).card = S.card := by
            intro S
            rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
          have htype : ∀ S ∈ F, S ⊆ A ∨ (S ∩ A).card = 2 := by
            intro S hS
            by_contra hcon
            push Not at hcon
            obtain ⟨c1, c2⟩ := hcon
            have c3 := hpart S
            rw [hF1 S hS] at c3
            have c4 : (S ∩ Aᶜ).card ≤ 3 := h2 ▸ card_le_card inter_subset_right
            have c5 : (S ∩ Aᶜ).card ≠ 0 := by
              intro h0
              apply c1
              intro x hx
              by_contra hxA
              have : x ∈ S ∩ Aᶜ := mem_inter.2 ⟨hx, mem_compl.2 hxA⟩
              rw [card_eq_zero.1 h0] at this; simp at this
            have c6 : (S ∩ Aᶜ).card = 1 ∨ (S ∩ A).card = 1 := by omega
            rcases c6 with c6 | c6
            · obtain ⟨w, hw⟩ := card_eq_one.1 c6
              have hw1 : w ∈ S ∩ Aᶜ := by rw [hw]; simp
              have hss : S.erase w ⊆ A := by
                intro x hx
                by_contra hxA
                have : x ∈ S ∩ Aᶜ := mem_inter.2 ⟨mem_of_mem_erase hx, mem_compl.2 hxA⟩
                rw [hw, mem_singleton] at this; exact (mem_erase.1 hx).1 this
              exact (h31 S hS w (mem_inter.1 hw1).1
                (fun z hz => hne' z (hss hz) w (mem_inter.1 hw1).2)).1 hss
            · obtain ⟨w, hw⟩ := card_eq_one.1 c6
              have hw1 : w ∈ S ∩ A := by rw [hw]; simp
              have hss : S.erase w ⊆ Aᶜ := by
                intro x hx
                rw [mem_compl]
                intro hxA
                have : x ∈ S ∩ A := mem_inter.2 ⟨mem_of_mem_erase hx, hxA⟩
                rw [hw, mem_singleton] at this; exact (mem_erase.1 hx).1 this
              exact (h31 S hS w (mem_inter.1 hw1).1
                (fun z hz => (hne' w (mem_inter.1 hw1).2 z (hss hz)).symm)).2 hss
          let φ : Finset (Fin (2 * 4 + 1)) → Finset (Fin (2 * 4 + 1)) := fun S => if S ⊆ A then A \ S else S ∩ A
          have hφ : F.image φ ⊆ powersetCard 2 A := by
            intro P hP
            obtain ⟨S, hS, rfl⟩ := mem_image.1 hP
            simp only [φ]
            split_ifs with c
            · refine mem_powersetCard.2 ⟨sdiff_subset, ?_⟩
              rw [card_sdiff_of_subset c, h1, hF1 S hS]
            · exact mem_powersetCard.2 ⟨inter_subset_right, (htype S hS).resolve_left c⟩
          have hfib : ∀ P ∈ F.image φ, (F.filter fun S => φ S = P).card ≤ 3 := by
            intro P _
            by_cases hS0 : ∃ S0 ∈ F, φ S0 = P ∧ S0 ⊆ A
            · obtain ⟨S0, d1, d2, d3⟩ := hS0
              have d2' : A \ S0 = P := by rw [← d2]; simp only [φ]; rw [ite_eq_left d3]
              have : (F.filter fun S => φ S = P) ⊆ {S0} := by
                intro S hS
                obtain ⟨e1, e2⟩ := mem_filter.1 hS
                rw [mem_singleton]
                by_cases e3 : S ⊆ A
                · simp only [φ] at e2
                  rw [ite_eq_left e3, ← d2'] at e2
                  rw [← Finset.sdiff_sdiff_eq_self e3, e2, Finset.sdiff_sdiff_eq_self d3]
                · exfalso
                  simp only [φ] at e2
                  rw [ite_eq_right e3, ← d2'] at e2
                  refine C.hint S e1 S0 d1 ?_
                  rw [Finset.disjoint_left]
                  intro x hx hx0
                  have : x ∈ A \ S0 := by rw [← e2]; exact mem_inter.2 ⟨hx, d3 hx0⟩
                  exact (mem_sdiff.1 this).2 hx0
              exact (card_le_card this).trans (by simp)
            · push Not at hS0
              have h3 : ((F.filter fun S => φ S = P).image fun S => S ∩ Aᶜ).card = (F.filter fun S => φ S = P).card := by
                refine card_image_of_injOn fun S hS S' hS' h => ?_
                obtain ⟨e1, e2⟩ := mem_filter.1 hS
                obtain ⟨e1', e2'⟩ := mem_filter.1 hS'
                have g1 := hS0 S e1 e2
                have g2 := hS0 S' e1' e2'
                simp only [φ] at e2 e2'
                rw [ite_eq_right g1] at e2
                rw [ite_eq_right g2] at e2'
                have h' : S ∩ Aᶜ = S' ∩ Aᶜ := h
                have hu : ∀ S : Finset (Fin (2 * 4 + 1)), S = S ∩ A ∪ S ∩ Aᶜ := by
                  intro S; rw [← inter_union_distrib_left, union_compl, inter_univ]
                rw [hu S, hu S', h', e2, e2']
              rw [← h3]
              have h4 : ((F.filter fun S => φ S = P).image fun S => S ∩ Aᶜ) ⊆ powersetCard 2 Aᶜ := by
                intro Q hQ
                obtain ⟨S, hS, rfl⟩ := mem_image.1 hQ
                obtain ⟨e1, e2⟩ := mem_filter.1 hS
                refine mem_powersetCard.2 ⟨inter_subset_right, ?_⟩
                have := hpart S
                rw [hF1 S e1, (htype S e1).resolve_left (hS0 S e1 e2)] at this
                omega
              refine (card_le_card h4).trans ?_
              rw [card_powersetCard, h2]; decide
          have h5 := card_le_mul_card_image F 3 hfib
          have h6 := card_le_card hφ
          rw [card_powersetCard, h1, show Nat.choose 6 2 = 15 by decide] at h6
          omega
  rcases Nat.lt_or_ge 4 ((univ : Finset (Fin (2 * 4 + 1))).filter fun x => f {x} = α).card with h | h
  · exact key α β hαβ hL1 h
  · refine key β α hαβ.symm (by rw [hL1, pair_comm]) ?_
    have h1 : (univ : Finset (Fin (2 * 4 + 1))) ⊆ (univ.filter fun x => f {x} = α) ∪
        univ.filter fun x => f {x} = β := by
      intro x _
      have := C.h1' x
      rw [hL1, mem_insert, mem_singleton] at this
      simpa [mem_union, mem_filter] using this
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_univ, hW] at h2
    omega

theorem two_classes {f : Finset (Fin (2 * 4 + 1)) → ℕ} {R : ℕ → Finset (Fin (2 * 4 + 1))}
    {v : Fin (2 * 4 + 1)} {b : ℕ} {F : Finset (Finset (Fin (2 * 4 + 1)))} {T L1 L2 : Finset ℕ}
    (C : Conf 4 f R v b F T L1 L2) (hL : L1.card = 2) (hb1 : 5 ≤ b) (hb : b ≤ 8) : L2.card < b + 1 := by
  classical
  have h : sd9c.Ok 4 := by decide +kernel
  have hr : sd9c.run 4 6 400 = true := by decide +kernel
  have hav := C.avg (by norm_num) h.2.1 SD.lam_nonneg SD.nu_nonneg (h.perCycle (by norm_num) hr)
    SD.c_nonneg (Or.inl (by rw [hL]))
    (fun u _ => ent sd9c.z0 u) (fun u _ => (h.z1_nonneg u).trans (h.z_le u))
    (fun a a1 a2 => (h.hcr a a1 a2).trans (add_le_add le_rfl (zz_le h _ _)))
    (fun a e a1 a2 a3 a4 a5 => ⟨((h.hz1 a e a1 a2 a3 a4 a5).1).trans (zz_le h _ _),
      fun _ => ((h.hz1 a e a1 a2 a3 a4 a5).1).trans (zz_le h _ _)⟩)
    (fun a e a1 a2 a3 => (h.hz2 a e a1 a2 a3).trans (zz_le h _ _)) L2 Subset.rfl
  have hN : 56 - b ≤ F.card := by
    have := C.hb; have : (2 * 4).choose (4 - 1) = 56 := by decide
    omega
  have hs := sum_by_size (R := R) (f := f) L2 (fun u _ => ent sd9c.z0 u)
    (fun u => if u = 2 then 1 / 22 * 17 else if u = 3 then 13 / 352 * (84 - (shl 4 (56 - b) 3 : ℕ)) else 0)
    (by
      intro u hu1 hu2
      rw [sum_const, nsmul_eq_mul]
      split_ifs with c1 c2
      · subst c1
        have h1 := low_pairs C hL hb
        have h2 : (((powersetCard 2 (univ : Finset (Fin (2 * 4 + 1)))).filter fun D => f D ∈ L2).card : ℚ) ≤ 17 := by
          exact_mod_cast h1
        have h3 : ent sd9c.z0 2 = 1 / 22 := by decide +kernel
        rw [h3]; linarith
      · subst c2
        obtain ⟨Ex, a1, a2, a3⟩ := C.excluded (by norm_num) hN (u := 3) (by norm_num) (by norm_num)
        have h1 : (powersetCard 3 (univ : Finset (Fin (2 * 4 + 1)))).filter (fun D => f D ∈ L2) ⊆
            powersetCard 3 univ \ Ex := by
          intro D hD
          obtain ⟨b1, b2⟩ := mem_filter.1 hD
          refine mem_sdiff.2 ⟨b1, fun hE => ?_⟩
          have := a3 D hE b2; have := (C.h2 _ b2).2.1
          omega
        have h2 := card_le_card h1
        rw [card_sdiff_of_subset a1, card_powersetCard, card_univ, Fintype.card_fin,
          show Nat.choose (2 * 4 + 1) 3 = 84 by decide] at h2
        have h4 : shl 4 (56 - b) 3 ≤ 84 := by
          have := card_le_card a1
          rw [card_powersetCard, card_univ, Fintype.card_fin, show Nat.choose (2 * 4 + 1) 3 = 84 by decide] at this
          omega
        have h5 : ((powersetCard 3 (univ : Finset (Fin (2 * 4 + 1)))).filter (fun D => f D ∈ L2)).card +
          shl 4 (56 - b) 3 ≤ 84 := by omega
        have h6 : (((powersetCard 3 (univ : Finset (Fin (2 * 4 + 1)))).filter (fun D => f D ∈ L2)).card : ℚ) +
          (shl 4 (56 - b) 3 : ℕ) ≤ 84 := by exact_mod_cast h5
        have h3 : ent sd9c.z0 3 = 13 / 352 := by decide +kernel
        rw [h3]; linarith
      · have h3 : ∀ u ∈ Icc 1 (2 * 4), u ≠ 2 → u ≠ 3 → ent sd9c.z0 u = 0 := by decide +kernel
        rw [h3 u (mem_Icc.2 ⟨hu1, hu2⟩) c1 c2, mul_zero])
  have hfin : ∀ b ∈ Icc 5 8, sd9c.g * (b : ℕ) + ∑ u ∈ Icc 1 (2 * 4),
      (if u = 2 then (1 / 22 * 17 : ℚ) else if u = 3 then 13 / 352 * (84 - (shl 4 (56 - b) 3 : ℕ)) else 0) <
        (b : ℕ) + 1 := by decide +kernel
  have h7 := hfin b (mem_Icc.2 ⟨hb1, hb⟩)
  have h8 : (L2.card : ℚ) < (b : ℕ) + 1 := lt_of_le_of_lt (hav.trans (add_le_add le_rfl hs)) h7
  exact_mod_cast h8

theorem odd4 : Bound (2 * 4 + 1) := by
  classical
  refine bound_of_conf (by norm_num) fun f R v b F T L1 L2 C => ?_
  have hc := two_le_cZ (m := 4 + 1) (by omega)
  have hL1 : 0 < L1.card := card_pos.2 ⟨_, C.h1' ⟨0, by omega⟩⟩
  rcases Nat.lt_or_ge (6 * (badAt 4 F v).card) ((2 * 4).choose (4 - 1)) with hnr | hfr
  · exact C.near_done2 (d := sd9e) (tot := 7) (fuel := 400) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by omega) (by decide +kernel) hnr
  have hb := C.far_min (by norm_num) (bmin := 5) (by decide +kernel) hfr
  rcases Nat.lt_or_ge L1.card 3 with h3 | h3
  · obtain h1 | h2 : L1.card = 1 ∨ L1.card = 2 := by omega
    · have h := C.far_done (d := sd9c) (tot := 6) (fuel := 400) (b1 := 5) (b2 := 13) (s := 2) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) hb
      have h' : L2.card < b + 2 := by exact_mod_cast h
      omega
    · rcases Nat.lt_or_ge b 9 with h9 | h9
      · have := two_classes C h2 hb (by omega); omega
      · have h := C.far_done (d := sd9b) (tot := 6) (fuel := 400) (b1 := 9) (b2 := 32) (s := 1) (by norm_num)
          (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h9
        have h' : L2.card < b + 1 := by exact_mod_cast h
        omega
  · have hs : ∀ i ∈ L1, ∃ x : Fin (2 * 4 + 1), f {x} = i := by
      intro i hi
      obtain ⟨h1, h2⟩ := C.h1 i hi
      obtain ⟨x, hx⟩ := card_eq_one.1 h2
      exact ⟨x, by rw [← hx, (C.hR i h1).2.2.1]⟩
    have h15 : 15 ≤ b := by
      obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.1 h3
      obtain ⟨x, rfl⟩ := hs i hi
      obtain ⟨y, rfl⟩ := hs j hj
      obtain ⟨w, rfl⟩ := hs l hl
      have h5 := three_singles (by norm_num) (Fintype.card_fin _) C.hf C.hF C.hint hij hil hjl
      have h6 := C.hb
      have h7 : (2 * 4 - 2).choose (4 - 2) = 15 := by decide
      omega
    have h8 : L1.card ≤ 2 * 4 + 1 := by
      have : L1 ⊆ (univ : Finset (Fin (2 * 4 + 1))).image fun x => f {x} := by
        intro i hi
        obtain ⟨x, hx⟩ := hs i hi
        exact mem_image.2 ⟨x, mem_univ _, hx⟩
      exact (card_le_card this).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
    rcases Nat.lt_or_ge L1.card 4 with h4 | h4
    · have h := C.far_done (d := sd9d) (tot := 5) (fuel := 400) (b1 := 15) (b2 := 32) (s := 0) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h15
      have h' : (L2.card : ℚ) < b := by linarith
      have h'' : L2.card < b := by exact_mod_cast h'
      omega
    rcases Nat.lt_or_ge L1.card 7 with h7 | h7
    · have h := C.far_done (d := sd9f) (tot := 4) (fuel := 400) (b1 := 15) (b2 := 15) (s := -3) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h15
      have h' : (L2.card : ℚ) + 3 < b := by linarith
      have h'' : L2.card + 3 < b := by exact_mod_cast h'
      omega
    · have h := C.far_done (d := sd9g) (tot := 1) (fuel := 400) (b1 := 15) (b2 := 15) (s := -6) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h15
      have h' : (L2.card : ℚ) + 6 < b := by linarith
      have h'' : L2.card + 6 < b := by exact_mod_cast h'
      omega

end ArStar
