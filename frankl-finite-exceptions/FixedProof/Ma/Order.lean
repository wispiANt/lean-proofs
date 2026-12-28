module

public import FixedProof.Ma.Spread
public import Mathlib.Combinatorics.KatonaCircle
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Ma, arXiv:2612.29659, proof of Lemma 4.1: the random sets `R_x`, `Z_x` from a random ordering of `[n] \ [p]`,
as an exact count over all orderings. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- What the proof of Lemma 4.1 uses of the random sets. `Ω` is a finite probability space with uniform measure. -/
structure Rnd (n d m p r : ℕ) (T : PointSet n) {Ω : Type} [Fintype Ω] (R Z : Ω → ℕ → PointSet n) : Prop where
  subR : ∀ ω x, R ω x ⊆ T
  subZ : ∀ ω x, Z ω x ⊆ T
  mono : ∀ ω x y, x ≤ y → Z ω y ⊆ Z ω x
  fill : ∀ ω x y, r ≤ (R ω x ∪ Z ω y).card + (n - p - (d - x) - (d - y))
  cR : ∀ x, ∀ Y ⊆ T, wt n d p x * (univ.filter fun ω => R ω x = Y).card = Fintype.card Ω * wt n d m (x + Y.card)
  cZ : ∀ x, ∀ Y ⊆ T, wt n d p x * (univ.filter fun ω => Z ω x = Y).card = Fintype.card Ω * wt n d m (x + Y.card)

theorem fiber_card' {α : Type*} [Fintype α] [DecidableEq α] {a : ℕ} {G A : Finset α} (hA : A ⊆ G) (h : A.card ≤ a) :
    (univ.filter fun S : Finset α => S.card = a ∧ S ∩ G = A).card = (Fintype.card α - G.card).choose (a - A.card) := by
  rw [show Fintype.card α - G.card = Gᶜ.card by rw [card_compl], ← card_powersetCard]
  refine card_bij' (fun S _ => S \ G) (fun B _ => A ∪ B) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
    have := card_sdiff_add_card_inter S G
    rw [h2] at this; omega
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    have hd : Disjoint A B := disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx') (hA hx)
    refine mem_filter.mpr ⟨mem_univ _, by rw [card_union_of_disjoint hd]; omega, ?_⟩
    rw [union_inter_distrib_right, inter_eq_left.mpr hA, disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx) hx'), union_empty]
  · intro S hS
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
    rw [← h2, union_comm]; exact sdiff_union_inter S G
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hA, empty_union]
    exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hx' => mem_compl.mp (h1 hx) hx')

/-- the first `a` places -/
def fst {X : Type*} [Fintype X] (ω : Numbering X) (a : ℕ) : Finset X := univ.filter fun x => (ω x).val < a

theorem fst_card {X : Type*} [Fintype X] (ω : Numbering X) {a : ℕ} (ha : a ≤ Fintype.card X) : (fst ω a).card = a := by
  have h : (fst ω a).map ω.toEmbedding = (univ.filter fun i : Fin (Fintype.card X) => i.val < a) := by
    ext i
    simp only [mem_map, fst, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨x, h, rfl⟩; exact h, fun h => ⟨ω.symm i, by simpa using h, by simp⟩⟩
  have h2 := card_seg (n := Fintype.card X) ha
  rw [seg, ← h, card_map] at h2
  exact h2

theorem fst_eq {X : Type*} [Fintype X] [DecidableEq X] (ω : Numbering X) {a : ℕ} {S : Finset X}
    (hS : S.card = a) : fst ω a = S ↔ ω ∈ Numbering.prefixed S := by
  rw [Numbering.mem_prefixed, Numbering.IsPrefix, hS]
  constructor
  · rintro rfl x; simp [fst]
  · intro h; ext x; rw [h x]; simp [fst]

/-- the number of orderings whose first `a` places meet `G` in `A` -/
theorem fst_count {X : Type*} [Fintype X] [DecidableEq X] {G A : Finset X} (hA : A ⊆ G) {a : ℕ} (ha : a ≤ Fintype.card X)
    (hAa : A.card ≤ a) : (univ.filter fun ω : Numbering X => fst ω a ∩ G = A).card =
      (Fintype.card X - G.card).choose (a - A.card) * (a.factorial * (Fintype.card X - a).factorial) := by
  rw [← fiber_card' hA hAa, ← smul_eq_mul, ← sum_const, card_eq_sum_card_fiberwise (f := fun ω => fst ω a)
    (t := univ.filter fun S : Finset X => S.card = a ∧ S ∩ G = A)
    (fun ω hω => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fst_card ω ha, (mem_filter.mp (mem_coe.mp hω)).2⟩))]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
  have h3 : ((univ.filter fun ω : Numbering X => fst ω a ∩ G = A).filter fun ω => fst ω a = S) = Numbering.prefixed S := by
    ext ω
    rw [mem_filter, mem_filter, ← fst_eq ω h1]
    exact ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, by rw [h]; exact h2⟩, h⟩⟩
  rw [h3, Numbering.card_prefixed, h1]

/-- the points outside `[p]` -/
abbrev Out (n p : ℕ) : Type := {x : Fin n // p ≤ x.val}

theorem card_Out (hp : p ≤ n) : Fintype.card (Out n p) = n - p := by
  have h1 : (univ.filter fun x : Fin n => p ≤ x.val) = (seg n p)ᶜ := by ext x; simp
  rw [Fintype.card_subtype, h1, card_compl, card_seg hp, Fintype.card_fin]

/-- Ma's `R_x` -/
def RR (d : ℕ) (T : PointSet n) (ω : Numbering (Out n p)) (x : ℕ) : PointSet n :=
  T.filter fun y => ∃ h : p ≤ y.val, (ω ⟨y, h⟩).val < d - x
/-- Ma's `Z_x` -/
def ZZ (d : ℕ) (T : PointSet n) (ω : Numbering (Out n p)) (x : ℕ) : PointSet n :=
  T.filter fun y => ∃ h : p ≤ y.val, Fintype.card (Out n p) ≤ (ω ⟨y, h⟩).val + (d - x)

theorem RR_count (hm : m ≤ n) (hp : p + r = m) {T : PointSet n} (hT : ∀ y ∈ T, p ≤ y.val) (hTr : T.card = r) (x : ℕ)
    (Y : PointSet n) (hY : Y ⊆ T) : wt n d p x * (univ.filter fun ω : Numbering (Out n p) => RR d T ω x = Y).card =
      Fintype.card (Numbering (Out n p)) * wt n d m (x + Y.card) := by
  have hYr : Y.card ≤ r := hTr ▸ card_le_card hY
  have hN := card_Out (n := n) (p := p) (by omega)
  by_cases h0 : x ≤ d ∧ d - x ≤ n - p
  swap
  · have h1 : wt n d p x = 0 := by
      by_contra h; exact h0 (wt_pos_iff.mp (Nat.pos_of_ne_zero h))
    have h2 : wt n d m (x + Y.card) = 0 := by
      by_contra h
      have := wt_pos_iff.mp (Nat.pos_of_ne_zero h)
      exact h0 ⟨by omega, by omega⟩
    rw [h1, h2, zero_mul, mul_zero]
  obtain ⟨hx, ha⟩ := h0
  let G : Finset (Out n p) := univ.filter fun y => y.val ∈ T
  let A : Finset (Out n p) := univ.filter fun y => y.val ∈ Y
  have cardS : ∀ U ⊆ T, (univ.filter fun y : Out n p => y.val ∈ U).card = U.card := fun U hU => by
    have h : (univ.filter fun y : Out n p => y.val ∈ U).map (Function.Embedding.subtype _) = U := by
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
      exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨⟨y, hT y (hU h)⟩, h, rfl⟩⟩
    conv_rhs => rw [← h]
    rw [card_map]
  have hG : G.card = r := by rw [← hTr]; exact cardS T Subset.rfl
  have hA : A.card = Y.card := cardS Y hY
  have hAG : A ⊆ G := fun y hy => mem_filter.mpr ⟨mem_univ _, hY (mem_filter.mp hy).2⟩
  have key : ∀ ω : Numbering (Out n p), RR d T ω x = Y ↔ fst ω (d - x) ∩ G = A := fun ω => by
    constructor
    · intro h; ext y
      simp only [fst, G, A, mem_inter, mem_filter, mem_univ, true_and]
      rw [← h, RR, mem_filter]
      exact ⟨fun h => ⟨h.2, y.2, h.1⟩, fun ⟨h1, _, h2⟩ => ⟨h2, h1⟩⟩
    · intro h; ext y
      rw [RR, mem_filter]
      have h1 : ∀ hy : p ≤ y.val, ((ω ⟨y, hy⟩).val < d - x ∧ y ∈ T ↔ y ∈ Y) := fun hy => by
        have := Finset.ext_iff.mp h ⟨y, hy⟩
        simpa only [fst, G, A, mem_inter, mem_filter, mem_univ, true_and] using this
      exact ⟨fun ⟨a, hy, b⟩ => (h1 hy).mp ⟨b, a⟩, fun a => ⟨hY a, hT y (hY a), ((h1 _).mpr a).1⟩⟩
  have hO : Fintype.card (Numbering (Out n p)) = (n - p).factorial := by rw [Fintype.card_numbering, hN]
  rw [filter_congr fun ω _ => key ω, hO]
  by_cases hYa : Y.card ≤ d - x
  · rw [fst_count hAG (by omega) (by omega), hN, hG, hA, wt, ite_eq_left hx, wt, ite_eq_left (by omega)]
    have h1 := Nat.choose_mul_factorial_mul_factorial ha
    rw [← h1, show n - p - r = n - m by omega, show d - x - Y.card = d - (x + Y.card) by omega]
    ring
  · have h2 : (univ.filter fun ω : Numbering (Out n p) => fst ω (d - x) ∩ G = A) = ∅ := by
      refine filter_eq_empty_iff.mpr fun ω _ h => hYa ?_
      have h1 : (fst ω (d - x) ∩ G).card ≤ (fst ω (d - x)).card := card_le_card inter_subset_left
      rwa [h, hA, fst_card ω (show d - x ≤ _ by omega)] at h1
    have h3 : wt n d m (x + Y.card) = 0 := by rw [wt, ite_eq_right (by omega)]
    rw [h2, h3, card_empty, mul_zero, mul_zero]

theorem rnd (hm : m ≤ n) (hp : p + r = m) {T : PointSet n} (hT : ∀ y ∈ T, p ≤ y.val) (hTr : T.card = r) :
    Rnd n d m p r T (Ω := Numbering (Out n p)) (RR d T) (ZZ d T) := by
  have hN := card_Out (n := n) (p := p) (by omega)
  refine ⟨fun _ _ => filter_subset _ _, fun _ _ => filter_subset _ _, fun ω x y h z hz => ?_, fun ω x y => ?_,
    fun x Y hY => RR_count hm hp hT hTr x Y hY, fun x Y hY => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1, h2, by omega⟩
  · -- the missing points lie between the first and the last places
    have h1 : (T \ (RR d T ω x ∪ ZZ d T ω y)).card ≤ (Ico (d - x) (n - p - (d - y))).card := by
      refine card_le_card_of_injOn (fun z => if h : p ≤ z.val then (ω ⟨z, h⟩).val else 0) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
      · obtain ⟨h2, h3⟩ := mem_sdiff.mp (mem_coe.mp hz)
        have hz := hT z h2
        rw [mem_union, not_or] at h3
        have h4 : ¬ (ω ⟨z, hz⟩).val < d - x := fun h => h3.1 (mem_filter.mpr ⟨h2, hz, h⟩)
        have h5 : ¬ Fintype.card (Out n p) ≤ (ω ⟨z, hz⟩).val + (d - y) := fun h => h3.2 (mem_filter.mpr ⟨h2, hz, h⟩)
        simp only [dite_eq_left hz, mem_coe, mem_Ico]
        omega
      · have a := hT z (mem_sdiff.mp (mem_coe.mp hz)).1
        have b := hT z' (mem_sdiff.mp (mem_coe.mp hz')).1
        simp only [dite_eq_left a, dite_eq_left b] at h
        exact congrArg Subtype.val (ω.injective (Fin.ext h))
    have h2 : RR d T ω x ∪ ZZ d T ω y ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [Nat.card_Ico, card_sdiff_of_subset h2, hTr] at h1
    omega
  · rw [← RR_count (d := d) hm hp hT hTr x Y hY]
    congr 1
    refine card_equiv ((Equiv.refl _).equivCongr Fin.revPerm) fun ω => ?_
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
    have : ZZ d T ω x = RR d T ((Equiv.refl _).equivCongr Fin.revPerm ω) x := by
      ext y
      rw [ZZ, RR, mem_filter, mem_filter]
      refine and_congr_right fun _ => exists_congr fun hy => ?_
      have h2 := (ω ⟨y, hy⟩).2
      simp only [Equiv.equivCongr_apply_apply, Equiv.refl_symm, Equiv.refl_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [this]
end Ma
