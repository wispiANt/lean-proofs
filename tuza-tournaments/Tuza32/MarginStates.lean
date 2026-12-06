module

public import Tuza32.MarginCore

@[expose] public section

/-!
# Tuza 32, Lemma D for `n ≡ 2 (mod 12)`: labels, cluster states and their weights

Labels of the dipole-anchored design (tuza32-w5-opus-redesign/RESULT.md, Lemma D) with `d` dipoles:
`none` is the anchor `x`, `some none` is `u`, and `some (some (j, r, e))` is element `e` of pair `r`
of dipole `j`. The matching `M` pairs `(j, r, false)` with `(j, r, true)`.

A cluster state with no same-side `R`-edge beyond the minimum is a set `Z` of `κ` dipoles sent wholly to
the out-side `O`, and for every other dipole the pair `o j` sent to `O`. We average over
`Z ∈ powersetCard κ` and all `o : Fin d → Bool` (the orientation bits of dipoles in `Z` are ignored, which
only repeats each state `2^κ` times). This is the minimum-cost distribution of `symb.py` for residue 2.

`sumU`, `sumDiag`, `sumGen`: the state sum of `φ(#labels on O)` over a triangle of each type equals
`|St| ∑ᵢ wᵢ φ i`, with the exact hypergeometric weights `wU`, `wD`, `wG`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin

/-- Labels of the design with `d` dipoles. -/
abbrev Lbl (d : ℕ) := Option (Option (Fin d × Bool × Bool))

/-- The label `u`. -/
def lu {d : ℕ} : Lbl d := some none
/-- Element `e` of pair `r` of dipole `j`. -/
def lp {d : ℕ} (j : Fin d) (r e : Bool) : Lbl d := some (some (j, r, e))

variable {d : ℕ}

/-- A `u`-triangle: `u` and two labels on different dipoles. -/
def IsU (B : Finset (Lbl d)) : Prop :=
  ∃ (j₁ j₂ : Fin d) (r₁ e₁ r₂ e₂ : Bool), j₁ ≠ j₂ ∧ B = {lu, lp j₁ r₁ e₁, lp j₂ r₂ e₂}

/-- A diagonal triangle: one label of each pair of dipole `j` and a label of another dipole. -/
def IsDiag (B : Finset (Lbl d)) : Prop :=
  ∃ (j j' : Fin d) (e₁ e₂ r' e' : Bool), j ≠ j' ∧ B = {lp j false e₁, lp j true e₂, lp j' r' e'}

/-- A `(1,1,1)`-triangle: labels on three different dipoles. -/
def IsGen (B : Finset (Lbl d)) : Prop :=
  ∃ (j₁ j₂ j₃ : Fin d) (r₁ e₁ r₂ e₂ r₃ e₃ : Bool), j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    B = {lp j₁ r₁ e₁, lp j₂ r₂ e₂, lp j₃ r₃ e₃}

/-! ## Sides and states -/

/-- Side of a non-anchor label (`true` = out-side `O`). -/
def sideW (uO : Bool) (Z : Finset (Fin d)) (o : Fin d → Bool) : Option (Fin d × Bool × Bool) → Bool
  | none => uO
  | some (j, r, _) => decide (j ∈ Z) || (o j == r)

/-- Class of a label: `0` the anchor, `1` out-side, `2` in-side. -/
def labC (uO : Bool) (Z : Finset (Fin d)) (o : Fin d → Bool) : Lbl d → Fin 3
  | none => 0
  | some w => if sideW uO Z o w then 1 else 2

/-- The states. -/
def St (d κ : ℕ) : Finset (Finset (Fin d) × (Fin d → Bool)) := (powersetCard κ univ) ×ˢ univ

lemma card_St (κ : ℕ) : (St d κ).card = d.choose κ * 2 ^ d := by
  simp [St, card_product, card_powersetCard]

lemma card_filter_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (p : α → Prop) [DecidablePred p] :
    (({a, b, c} : Finset α).filter p).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := by
  rw [card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
  ring

lemma card_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]), card_singleton]

/-! ## Orientation bits -/

lemma card_prod_ite (J : Finset (Fin d)) :
    ∏ j : Fin d, (if j ∈ J then 1 else 2 : ℕ) = 2 ^ (d - J.card) := by
  rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

lemma card_fiber3 {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (b₁ b₂ b₃ : Bool) :
    (univ.filter fun o : Fin d → Bool => (o j₁, o j₂, o j₃) = (b₁, b₂, b₃)).card = 2 ^ (d - 3) := by
  have e : (univ.filter fun o : Fin d → Bool => (o j₁, o j₂, o j₃) = (b₁, b₂, b₃)) =
      Fintype.piFinset (fun j => if j = j₁ then {b₁} else if j = j₂ then {b₂} else
        if j = j₃ then {b₃} else univ) := by
    ext o
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩ j
      split_ifs with g1 g2 g3
      · subst g1; simp [h1]
      · subst g2; simp [h2]
      · subst g3; simp [h3]
      · exact mem_univ _
    · intro h
      have h1 := h j₁
      have h2 := h j₂
      have h3 := h j₃
      simp only [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23, if_true, if_false,
        mem_singleton] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  rw [e, Fintype.card_piFinset]
  have : ∀ j, (if j = j₁ then ({b₁} : Finset Bool) else if j = j₂ then {b₂} else
      if j = j₃ then {b₃} else univ).card = if j ∈ ({j₁, j₂, j₃} : Finset (Fin d)) then 1 else 2 := by
    intro j
    by_cases g1 : j = j₁
    · simp [g1]
    · by_cases g2 : j = j₂
      · simp [g2, Ne.symm h12]
      · by_cases g3 : j = j₃
        · simp [g3, Ne.symm h13, Ne.symm h23]
        · simp [g1, g2, g3]
  rw [prod_congr rfl fun j _ => this j, card_prod_ite, card_three h12 h13 h23]

lemma card_fiber2 {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    (univ.filter fun o : Fin d → Bool => (o j₁, o j₂) = (b₁, b₂)).card = 2 ^ (d - 2) := by
  have e : (univ.filter fun o : Fin d → Bool => (o j₁, o j₂) = (b₁, b₂)) =
      Fintype.piFinset (fun j => if j = j₁ then {b₁} else if j = j₂ then {b₂} else univ) := by
    ext o
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with g1 g2
      · subst g1; simp [h1]
      · subst g2; simp [h2]
      · exact mem_univ _
    · intro h
      have h1 := h j₁
      have h2 := h j₂
      simp only [h12, Ne.symm h12, if_true, if_false, mem_singleton] at h1 h2
      exact ⟨h1, h2⟩
  rw [e, Fintype.card_piFinset]
  have : ∀ j, (if j = j₁ then ({b₁} : Finset Bool) else if j = j₂ then {b₂} else univ).card =
      if j ∈ ({j₁, j₂} : Finset (Fin d)) then 1 else 2 := by
    intro j
    by_cases g1 : j = j₁
    · simp [g1]
    · by_cases g2 : j = j₂
      · simp [g2, Ne.symm h12]
      · simp [g1, g2]
  rw [prod_congr rfl fun j _ => this j, card_prod_ite, card_pair h12]

lemma sum_o3 {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (G : Bool → Bool → Bool → ℚ) :
    ∑ o : Fin d → Bool, G (o j₁) (o j₂) (o j₃) =
      2 ^ (d - 3) * ∑ b₁, ∑ b₂, ∑ b₃, G b₁ b₂ b₃ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun o : Fin d → Bool => (o j₁, o j₂, o j₃)) (fun _ _ => mem_univ _)]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b₁ _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b₂ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b₃ _ => ?_
  rw [sum_congr rfl (g := fun _ => G b₁ b₂ b₃) (fun o ho => by
    have h := (mem_filter.1 ho).2
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2])]
  rw [sum_const, card_fiber3 h12 h13 h23, nsmul_eq_mul]
  push_cast; ring

lemma sum_o2 {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (G : Bool → Bool → ℚ) :
    ∑ o : Fin d → Bool, G (o j₁) (o j₂) = 2 ^ (d - 2) * ∑ b₁, ∑ b₂, G b₁ b₂ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun o : Fin d → Bool => (o j₁, o j₂)) (fun _ _ => mem_univ _)]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b₂ _ => ?_
  rw [sum_congr rfl (g := fun _ => G b₁ b₂) (fun o ho => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ (mem_filter.1 ho).2
    rw [h1, h2])]
  rw [sum_const, card_fiber2 h12, nsmul_eq_mul]
  push_cast; ring

/-! ## The `κ`-subset `Z` -/

/-- Number of `κ`-subsets `Z` of `Fin d` meeting a fixed `k`-set in a fixed `c`-subset. -/
def cZ (d κ k c : ℕ) : ℕ := if c ≤ κ then (d - k).choose (κ - c) else 0

lemma inter_eq_iff {J A Z : Finset (Fin d)} (hA : A ⊆ J) :
    Z ∩ J = A ↔ ∀ v ∈ J, (v ∈ Z ↔ v ∈ A) := by
  constructor
  · rintro rfl v hv; simp [hv]
  · intro h; ext v; simp only [mem_inter]; constructor
    · rintro ⟨h1, h2⟩; exact (h v h2).1 h1
    · intro hv; exact ⟨(h v (hA hv)).2 hv, hA hv⟩

theorem card_Zfib (J A : Finset (Fin d)) (hA : A ⊆ J) (κ : ℕ) :
    ((powersetCard κ (univ : Finset (Fin d))).filter fun Z => Z ∩ J = A).card =
      cZ d κ J.card A.card := by
  unfold cZ
  split_ifs with h
  · have hU : (univ \ J).card = d - J.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [← hU, ← card_powersetCard]
    refine card_nbij' (fun Z => Z \ J) (fun W => W ∪ A) ?_ ?_ ?_ ?_
    · intro Z hZ
      simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, subset_univ, true_and] at hZ
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff, inter_comm, hZ.2, hZ.1]
    · intro W hW
      simp only [mem_coe, mem_powersetCard] at hW
      have hWJ : Disjoint W J := by
        rw [disjoint_left]; intro v hv hvJ; exact (mem_sdiff.1 (hW.1 hv)).2 hvJ
      have hWA : Disjoint W A := hWJ.mono_right hA
      simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, subset_univ, true_and]
      refine ⟨by rw [card_union_of_disjoint hWA, hW.2]; omega, ?_⟩
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hWJ, empty_union,
        inter_eq_left.2 hA]
    · intro Z hZ
      simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, subset_univ, true_and] at hZ
      ext v
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨h1, -⟩ | h1)
        · exact h1
        · rw [← hZ.2] at h1; exact (mem_inter.1 h1).1
      · intro hv
        by_cases hvJ : v ∈ J
        · right; rw [← hZ.2]; exact mem_inter.2 ⟨hv, hvJ⟩
        · left; exact ⟨hv, hvJ⟩
    · intro W hW
      simp only [mem_coe, mem_powersetCard] at hW
      ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (hA h1) h2
      · intro hv; exact ⟨Or.inl hv, (mem_sdiff.1 (hW.1 hv)).2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro Z hZ hZA
    have := card_le_card (inter_subset_left : Z ∩ J ⊆ Z)
    rw [hZA, (mem_powersetCard.1 hZ).2] at this
    omega

lemma decide_eq_iff' (p : Prop) [Decidable p] (b : Bool) : decide p = b ↔ (p ↔ b = true) := by
  cases b <;> simp

lemma card_Zfib3 {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (κ : ℕ)
    (z₁ z₂ z₃ : Bool) :
    ((powersetCard κ (univ : Finset (Fin d))).filter fun Z =>
        (decide (j₁ ∈ Z), decide (j₂ ∈ Z), decide (j₃ ∈ Z)) = (z₁, z₂, z₃)).card =
      cZ d κ 3 (z₁.toNat + z₂.toNat + z₃.toNat) := by
  set J : Finset (Fin d) := {j₁, j₂, j₃}
  set A := J.filter fun v => (v = j₁ ∧ z₁ = true) ∨ (v = j₂ ∧ z₂ = true) ∨ (v = j₃ ∧ z₃ = true)
  have hA : A ⊆ J := filter_subset _ _
  have m1 : j₁ ∈ A ↔ z₁ = true := by simp [A, J, h12, h13]
  have m2 : j₂ ∈ A ↔ z₂ = true := by simp [A, J, Ne.symm h12, h23]
  have m3 : j₃ ∈ A ↔ z₃ = true := by simp [A, J, Ne.symm h13, Ne.symm h23]
  have hcA : A.card = z₁.toNat + z₂.toNat + z₃.toNat := by
    simp only [A, J]
    rw [card_filter_three h12 h13 h23]
    cases z₁ <;> cases z₂ <;> cases z₃ <;> simp [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  rw [← hcA, ← card_three h12 h13 h23, ← card_Zfib J A hA κ]
  congr 1
  apply filter_congr
  intro Z _
  rw [inter_eq_iff hA]
  simp only [J, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Prod.mk.injEq,
    decide_eq_iff', m1, m2, m3]

lemma card_Zfib2 {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (κ : ℕ) (z₁ z₂ : Bool) :
    ((powersetCard κ (univ : Finset (Fin d))).filter fun Z =>
        (decide (j₁ ∈ Z), decide (j₂ ∈ Z)) = (z₁, z₂)).card = cZ d κ 2 (z₁.toNat + z₂.toNat) := by
  set J : Finset (Fin d) := {j₁, j₂}
  set A := J.filter fun v => (v = j₁ ∧ z₁ = true) ∨ (v = j₂ ∧ z₂ = true)
  have hA : A ⊆ J := filter_subset _ _
  have m1 : j₁ ∈ A ↔ z₁ = true := by simp [A, J, h12]
  have m2 : j₂ ∈ A ↔ z₂ = true := by simp [A, J, Ne.symm h12]
  have hcA : A.card = z₁.toNat + z₂.toNat := by
    simp only [A, J]
    rw [card_filter, sum_insert (by simp [h12]), sum_singleton]
    cases z₁ <;> cases z₂ <;> simp [h12, Ne.symm h12]
  rw [← hcA, ← card_pair h12, ← card_Zfib J A hA κ]
  congr 1
  apply filter_congr
  intro Z _
  rw [inter_eq_iff hA]
  simp only [J, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Prod.mk.injEq,
    decide_eq_iff', m1, m2]

lemma sum_Z3 {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (κ : ℕ)
    (H : Bool → Bool → Bool → ℚ) :
    ∑ Z ∈ powersetCard κ (univ : Finset (Fin d)), H (decide (j₁ ∈ Z)) (decide (j₂ ∈ Z)) (decide (j₃ ∈ Z)) =
      ∑ z₁, ∑ z₂, ∑ z₃, (cZ d κ 3 (z₁.toNat + z₂.toNat + z₃.toNat) : ℚ) * H z₁ z₂ z₃ := by
  rw [← sum_fiberwise_of_maps_to (t := univ)
    (g := fun Z : Finset (Fin d) => (decide (j₁ ∈ Z), decide (j₂ ∈ Z), decide (j₃ ∈ Z)))
    (fun _ _ => mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z₂ _ => ?_
  refine sum_congr rfl fun z₃ _ => ?_
  rw [sum_congr rfl (g := fun _ => H z₁ z₂ z₃) (fun Z hZ => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ (mem_filter.1 hZ).2
    simp only [Prod.mk.injEq] at h2
    rw [h1, h2.1, h2.2])]
  rw [sum_const, card_Zfib3 h12 h13 h23, nsmul_eq_mul]

lemma sum_Z2 {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (κ : ℕ) (H : Bool → Bool → ℚ) :
    ∑ Z ∈ powersetCard κ (univ : Finset (Fin d)), H (decide (j₁ ∈ Z)) (decide (j₂ ∈ Z)) =
      ∑ z₁, ∑ z₂, (cZ d κ 2 (z₁.toNat + z₂.toNat) : ℚ) * H z₁ z₂ := by
  rw [← sum_fiberwise_of_maps_to (t := univ)
    (g := fun Z : Finset (Fin d) => (decide (j₁ ∈ Z), decide (j₂ ∈ Z))) (fun _ _ => mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z₁ _ => ?_
  refine sum_congr rfl fun z₂ _ => ?_
  rw [sum_congr rfl (g := fun _ => H z₁ z₂) (fun Z hZ => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ (mem_filter.1 hZ).2
    rw [h1, h2])]
  rw [sum_const, card_Zfib2 h12, nsmul_eq_mul]

lemma sum_states3 {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (κ : ℕ)
    (Φ : Bool → Bool → Bool → Bool → Bool → Bool → ℚ) :
    ∑ s ∈ St d κ, Φ (decide (j₁ ∈ s.1)) (decide (j₂ ∈ s.1)) (decide (j₃ ∈ s.1)) (s.2 j₁) (s.2 j₂) (s.2 j₃) =
      2 ^ (d - 3) * ∑ z₁, ∑ z₂, ∑ z₃, (cZ d κ 3 (z₁.toNat + z₂.toNat + z₃.toNat) : ℚ) *
        ∑ b₁, ∑ b₂, ∑ b₃, Φ z₁ z₂ z₃ b₁ b₂ b₃ := by
  rw [St, sum_product]
  rw [sum_congr rfl fun Z _ => sum_o3 h12 h13 h23
    (Φ (decide (j₁ ∈ Z)) (decide (j₂ ∈ Z)) (decide (j₃ ∈ Z)))]
  rw [← mul_sum, sum_Z3 h12 h13 h23 κ (fun z₁ z₂ z₃ => ∑ b₁, ∑ b₂, ∑ b₃, Φ z₁ z₂ z₃ b₁ b₂ b₃)]

lemma sum_states2 {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂) (κ : ℕ) (Φ : Bool → Bool → Bool → Bool → ℚ) :
    ∑ s ∈ St d κ, Φ (decide (j₁ ∈ s.1)) (decide (j₂ ∈ s.1)) (s.2 j₁) (s.2 j₂) =
      2 ^ (d - 2) * ∑ z₁, ∑ z₂, (cZ d κ 2 (z₁.toNat + z₂.toNat) : ℚ) * ∑ b₁, ∑ b₂, Φ z₁ z₂ b₁ b₂ := by
  rw [St, sum_product]
  rw [sum_congr rfl fun Z _ => sum_o2 h12 (Φ (decide (j₁ ∈ Z)) (decide (j₂ ∈ Z)))]
  rw [← mul_sum, sum_Z2 h12 κ (fun z₁ z₂ => ∑ b₁, ∑ b₂, Φ z₁ z₂ b₁ b₂)]

/-! ## Hypergeometric counts -/

/-- Falling-factorial numerators for a fixed pattern with `c` of `3` dipoles in `Z`. -/
def F3 (d κ : ℚ) : ℕ → ℚ
  | 0 => (d - κ) * (d - κ - 1) * (d - κ - 2)
  | 1 => κ * (d - κ) * (d - κ - 1)
  | 2 => κ * (κ - 1) * (d - κ)
  | _ => κ * (κ - 1) * (κ - 2)

/-- The same with `c` of `2` dipoles in `Z`. -/
def F2 (d κ : ℚ) : ℕ → ℚ
  | 0 => (d - κ) * (d - κ - 1)
  | 1 => κ * (d - κ)
  | _ => κ * (κ - 1)

def D3 (d : ℚ) : ℚ := d * (d - 1) * (d - 2)
def D2 (d : ℚ) : ℚ := d * (d - 1)

lemma absorbA (N K : ℕ) : ((N : ℚ) + 1) * N.choose K = (N + 1).choose (K + 1) * ((K : ℚ) + 1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq N K

lemma absorbB (N K : ℕ) : (N.choose K : ℚ) * ((N : ℚ) + 1) = (N + 1).choose K * ((N : ℚ) + 1 - K) := by
  by_cases h : K ≤ N + 1
  · have := Nat.choose_mul_succ_eq N K
    have h' : ((N + 1 - K : ℕ) : ℚ) = (N : ℚ) + 1 - K := by rw [Nat.cast_sub h]; push_cast; ring
    rw [← h']; exact_mod_cast this
  · push_neg at h
    rw [Nat.choose_eq_zero_of_lt (by omega : N < K), Nat.choose_eq_zero_of_lt h]
    simp

theorem cZ3_spec (d κ c : ℕ) (hd : 3 ≤ d) (hc : c ≤ 3) :
    (cZ d κ 3 c : ℚ) * D3 d = d.choose κ * F3 d κ c := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 3 := ⟨d - 3, by omega⟩
  unfold cZ D3
  interval_cases c
  · simp only [zero_le, if_true, Nat.sub_zero, show N + 3 - 3 = N by omega, F3]
    have e0 := absorbB N κ
    have e1 := absorbB (N + 1) κ
    have e2 := absorbB (N + 2) κ
    push_cast at e0 e1 e2 ⊢
    linear_combination ((N : ℚ) + 2) * ((N : ℚ) + 3) * e0 + ((N : ℚ) + 1 - κ) * ((N : ℚ) + 3) * e1 +
      ((N : ℚ) + 1 - κ) * ((N : ℚ) + 2 - κ) * e2
  · rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp [F3]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 1 := ⟨κ - 1, by omega⟩
    simp only [show 1 ≤ K + 1 by omega, if_true, show N + 3 - 3 = N by omega,
      show K + 1 - 1 = K by omega, F3]
    have e0 := absorbB N K
    have e1 := absorbB (N + 1) K
    have e2 := absorbA (N + 2) K
    push_cast at e0 e1 e2 ⊢
    linear_combination ((N : ℚ) + 2) * ((N : ℚ) + 3) * e0 + ((N : ℚ) + 1 - K) * ((N : ℚ) + 3) * e1 +
      ((N : ℚ) + 2 - K) * ((N : ℚ) + 1 - K) * e2
  · rcases Nat.lt_or_ge κ 2 with hκ | hκ
    · interval_cases κ <;> simp [F3]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 2 := ⟨κ - 2, by omega⟩
    simp only [show 2 ≤ K + 2 by omega, if_true, show N + 3 - 3 = N by omega,
      show K + 2 - 2 = K by omega, F3]
    have e0 := absorbB N K
    have e1 := absorbA (N + 1) K
    have e2 := absorbA (N + 2) (K + 1)
    push_cast at e0 e1 e2 ⊢
    linear_combination ((N : ℚ) + 2) * ((N : ℚ) + 3) * e0 + ((N : ℚ) + 1 - K) * ((N : ℚ) + 3) * e1 +
      ((K : ℚ) + 1) * ((N : ℚ) + 1 - K) * e2
  · rcases Nat.lt_or_ge κ 3 with hκ | hκ
    · interval_cases κ <;> simp [F3]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 3 := ⟨κ - 3, by omega⟩
    simp only [show 3 ≤ K + 3 by omega, if_true, show N + 3 - 3 = N by omega,
      show K + 3 - 3 = K by omega, F3]
    have e0 := absorbA N K
    have e1 := absorbA (N + 1) (K + 1)
    have e2 := absorbA (N + 2) (K + 2)
    push_cast at e0 e1 e2 ⊢
    linear_combination ((N : ℚ) + 2) * ((N : ℚ) + 3) * e0 + ((K : ℚ) + 1) * ((N : ℚ) + 3) * e1 +
      ((K : ℚ) + 1) * ((K : ℚ) + 2) * e2

theorem cZ2_spec (d κ c : ℕ) (hd : 2 ≤ d) (hc : c ≤ 2) :
    (cZ d κ 2 c : ℚ) * D2 d = d.choose κ * F2 d κ c := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 2 := ⟨d - 2, by omega⟩
  unfold cZ D2
  interval_cases c
  · simp only [zero_le, if_true, Nat.sub_zero, show N + 2 - 2 = N by omega, F2]
    have e0 := absorbB N κ
    have e1 := absorbB (N + 1) κ
    push_cast at e0 e1 ⊢
    linear_combination ((N : ℚ) + 2) * e0 + ((N : ℚ) + 1 - κ) * e1
  · rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp [F2]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 1 := ⟨κ - 1, by omega⟩
    simp only [show 1 ≤ K + 1 by omega, if_true, show N + 2 - 2 = N by omega,
      show K + 1 - 1 = K by omega, F2]
    have e0 := absorbB N K
    have e1 := absorbA (N + 1) K
    push_cast at e0 e1 ⊢
    linear_combination ((N : ℚ) + 2) * e0 + ((N : ℚ) + 1 - K) * e1
  · rcases Nat.lt_or_ge κ 2 with hκ | hκ
    · interval_cases κ <;> simp [F2]
    obtain ⟨K, rfl⟩ : ∃ K, κ = K + 2 := ⟨κ - 2, by omega⟩
    simp only [show 2 ≤ K + 2 by omega, if_true, show N + 2 - 2 = N by omega,
      show K + 2 - 2 = K by omega, F2]
    have e0 := absorbA N K
    have e1 := absorbA (N + 1) (K + 1)
    push_cast at e0 e1 ⊢
    linear_combination ((N : ℚ) + 2) * e0 + ((K : ℚ) + 1) * e1

/-! ## Type weights -/

/-- `(1,1,1)`-triangles: probability of `i` labels on `O`. -/
def wG (d κ : ℚ) : ℕ → ℚ
  | 0 => F3 d κ 0 / 8 / D3 d
  | 1 => (3 * F3 d κ 0 / 8 + 3 * F3 d κ 1 / 4) / D3 d
  | 2 => (3 * F3 d κ 0 / 8 + 3 * F3 d κ 1 / 2 + 3 * F3 d κ 2 / 2) / D3 d
  | 3 => (F3 d κ 0 / 8 + 3 * F3 d κ 1 / 4 + 3 * F3 d κ 2 / 2 + F3 d κ 3) / D3 d
  | _ => 0

/-- `u`-triangles (`u` on `O` iff `uO`). -/
def wU (d κ : ℚ) : Bool → ℕ → ℚ
  | false, 0 => F2 d κ 0 / 4 / D2 d
  | false, 1 => (F2 d κ 0 / 2 + F2 d κ 1) / D2 d
  | false, 2 => (F2 d κ 0 / 4 + F2 d κ 1 + F2 d κ 2) / D2 d
  | true, 1 => F2 d κ 0 / 4 / D2 d
  | true, 2 => (F2 d κ 0 / 2 + F2 d κ 1) / D2 d
  | true, 3 => (F2 d κ 0 / 4 + F2 d κ 1 + F2 d κ 2) / D2 d
  | _, _ => 0

/-- Diagonal triangles. -/
def wD (d κ : ℚ) : ℕ → ℚ
  | 1 => F2 d κ 0 / 2 / D2 d
  | 2 => (F2 d κ 0 / 2 + 3 * F2 d κ 1 / 2) / D2 d
  | 3 => (F2 d κ 1 / 2 + F2 d κ 2) / D2 d
  | _ => 0

lemma pow_split (d k : ℕ) (h : k ≤ d) : (2 : ℚ) ^ d = 2 ^ (d - k) * 2 ^ k := by
  rw [← pow_add, Nat.sub_add_cancel h]

/-- State sum over a `(1,1,1)`-triangle. -/
theorem sumGen (φ : ℕ → ℚ) (uO : Bool) {κ : ℕ} (hd : 3 ≤ d) {j₁ j₂ j₃ : Fin d}
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (r₁ e₁ r₂ e₂ r₃ e₃ : Bool) :
    ∑ s ∈ St d κ, φ (({lp j₁ r₁ e₁, lp j₂ r₂ e₂, lp j₃ r₃ e₃} : Finset (Lbl d)).filter
      fun v => labC uO s.1 s.2 v = 1).card =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wG d κ i * φ i := by
  have q12 : (lp j₁ r₁ e₁ : Lbl d) ≠ lp j₂ r₂ e₂ := by simp [lp, h12]
  have q13 : (lp j₁ r₁ e₁ : Lbl d) ≠ lp j₃ r₃ e₃ := by simp [lp, h13]
  have q23 : (lp j₂ r₂ e₂ : Lbl d) ≠ lp j₃ r₃ e₃ := by simp [lp, h23]
  let Φ : Bool → Bool → Bool → Bool → Bool → Bool → ℚ :=
    fun z₁ z₂ z₃ b₁ b₂ b₃ : Bool =>
        φ ((if (if (z₁ || (b₁ == r₁)) then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₂ || (b₂ == r₂)) then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₃ || (b₃ == r₃)) then (1 : Fin 3) else 2) = 1 then 1 else 0))
  have step : ∀ s : Finset (Fin d) × (Fin d → Bool),
      φ (({lp j₁ r₁ e₁, lp j₂ r₂ e₂, lp j₃ r₃ e₃} : Finset (Lbl d)).filter
        fun v => labC uO s.1 s.2 v = 1).card =
      Φ
        (decide (j₁ ∈ s.1)) (decide (j₂ ∈ s.1)) (decide (j₃ ∈ s.1)) (s.2 j₁) (s.2 j₂) (s.2 j₃) := by
    intro s
    rw [card_filter_three q12 q13 q23]
    rfl
  rw [sum_congr rfl fun s _ => step s, sum_states3 h12 h13 h23 κ Φ]
  simp only [Φ]
  clear step Φ
  have hD : (D3 d : ℚ) ≠ 0 := by
    unfold D3
    have : (3 : ℚ) ≤ d := by exact_mod_cast hd
    apply mul_ne_zero (mul_ne_zero _ _) <;> linarith
  have hc : ∀ c, c ≤ 3 → (cZ d κ 3 c : ℚ) = d.choose κ * F3 d κ c / D3 d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ3_spec d κ c hd hc
  rw [pow_split d 3 hd]
  cases r₁ <;> cases r₂ <;> cases r₃ <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Nat.reduceAdd, Bool.false_eq_true, ite_true, ite_false,
      (by decide : ((2 : Fin 3) = 1) = False)]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
      sum_range_succ, sum_range_zero, wG]
    field_simp
    ring

/-- State sum over a `u`-triangle. -/
theorem sumU (φ : ℕ → ℚ) (uO : Bool) {κ : ℕ} (hd : 2 ≤ d) {j₁ j₂ : Fin d} (h12 : j₁ ≠ j₂)
    (r₁ e₁ r₂ e₂ : Bool) :
    ∑ s ∈ St d κ, φ (({lu, lp j₁ r₁ e₁, lp j₂ r₂ e₂} : Finset (Lbl d)).filter
      fun v => labC uO s.1 s.2 v = 1).card =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wU d κ uO i * φ i := by
  have q12 : (lu : Lbl d) ≠ lp j₁ r₁ e₁ := by simp [lp, lu]
  have q13 : (lu : Lbl d) ≠ lp j₂ r₂ e₂ := by simp [lp, lu]
  have q23 : (lp j₁ r₁ e₁ : Lbl d) ≠ lp j₂ r₂ e₂ := by simp [lp, h12]
  let Φ : Bool → Bool → Bool → Bool → ℚ :=
    fun z₁ z₂ b₁ b₂ : Bool =>
        φ ((if (if uO then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₁ || (b₁ == r₁)) then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₂ || (b₂ == r₂)) then (1 : Fin 3) else 2) = 1 then 1 else 0))
  have step : ∀ s : Finset (Fin d) × (Fin d → Bool),
      φ (({lu, lp j₁ r₁ e₁, lp j₂ r₂ e₂} : Finset (Lbl d)).filter
        fun v => labC uO s.1 s.2 v = 1).card =
      Φ
        (decide (j₁ ∈ s.1)) (decide (j₂ ∈ s.1)) (s.2 j₁) (s.2 j₂) := by
    intro s
    rw [card_filter_three q12 q13 q23]
    rfl
  rw [sum_congr rfl fun s _ => step s, sum_states2 h12 κ Φ]
  simp only [Φ]
  clear step Φ
  have hD : (D2 d : ℚ) ≠ 0 := by
    unfold D2
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    apply mul_ne_zero <;> linarith
  have hc : ∀ c, c ≤ 2 → (cZ d κ 2 c : ℚ) = d.choose κ * F2 d κ c / D2 d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ2_spec d κ c hd hc
  rw [pow_split d 2 hd]
  cases uO <;> cases r₁ <;> cases r₂ <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Nat.reduceAdd, Bool.false_eq_true, ite_true, ite_false,
      (by decide : ((2 : Fin 3) = 1) = False)]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num),
      sum_range_succ, sum_range_zero, wU]
    field_simp
    ring

/-- State sum over a diagonal triangle. -/
theorem sumDiag (φ : ℕ → ℚ) (uO : Bool) {κ : ℕ} (hd : 2 ≤ d) {j j' : Fin d} (hj : j ≠ j')
    (e₁ e₂ r' e' : Bool) :
    ∑ s ∈ St d κ, φ (({lp j false e₁, lp j true e₂, lp j' r' e'} : Finset (Lbl d)).filter
      fun v => labC uO s.1 s.2 v = 1).card =
      (d.choose κ : ℚ) * 2 ^ d * ∑ i ∈ range 4, wD d κ i * φ i := by
  have q12 : (lp j false e₁ : Lbl d) ≠ lp j true e₂ := by simp [lp]
  have q13 : (lp j false e₁ : Lbl d) ≠ lp j' r' e' := by simp [lp, hj]
  have q23 : (lp j true e₂ : Lbl d) ≠ lp j' r' e' := by simp [lp, hj]
  let Φ : Bool → Bool → Bool → Bool → ℚ :=
    fun z₁ z₂ b₁ b₂ : Bool =>
        φ ((if (if (z₁ || (b₁ == false)) then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₁ || (b₁ == true)) then (1 : Fin 3) else 2) = 1 then 1 else 0) +
          (if (if (z₂ || (b₂ == r')) then (1 : Fin 3) else 2) = 1 then 1 else 0))
  have step : ∀ s : Finset (Fin d) × (Fin d → Bool),
      φ (({lp j false e₁, lp j true e₂, lp j' r' e'} : Finset (Lbl d)).filter
        fun v => labC uO s.1 s.2 v = 1).card =
      Φ
        (decide (j ∈ s.1)) (decide (j' ∈ s.1)) (s.2 j) (s.2 j') := by
    intro s
    rw [card_filter_three q12 q13 q23]
    rfl
  rw [sum_congr rfl fun s _ => step s, sum_states2 hj κ Φ]
  simp only [Φ]
  clear step Φ
  have hD : (D2 d : ℚ) ≠ 0 := by
    unfold D2
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    apply mul_ne_zero <;> linarith
  have hc : ∀ c, c ≤ 2 → (cZ d κ 2 c : ℚ) = d.choose κ * F2 d κ c / D2 d := fun c hc => by
    rw [eq_div_iff hD]; exact cZ2_spec d κ c hd hc
  rw [pow_split d 2 hd]
  cases r' <;>
  · simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Bool.true_or, Bool.false_or,
      beq_self_eq_true, beq_false, beq_true, Bool.not_true, Bool.not_false,
      if_true, if_false, Nat.reduceAdd, Bool.false_eq_true, ite_true, ite_false,
      (by decide : ((2 : Fin 3) = 1) = False)]
    norm_num only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num),
      sum_range_succ, sum_range_zero, wD]
    field_simp
    ring

end Tuza32.Margin

end
