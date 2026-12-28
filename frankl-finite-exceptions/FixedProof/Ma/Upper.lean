module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Ma, arXiv:2612.29659, proof of Lemma 4.1: the fraction of `l`-sets that contain one of given `j`-sets. -/
open Finset
namespace Ma
variable {α : Type*} [DecidableEq α]

theorem upper_up {G A : Finset α} {j l : ℕ} (hjl : j ≤ l) {M : Finset (Finset α)} (h1 : A ⊆ G) (h2 : A.card = j)
    (hM : ∀ Y ⊆ G, Y.card = l → A ⊆ Y → Y ∈ M) : (G.card - j).choose (l - j) ≤ (M.filter fun Y => A ⊆ Y).card := by
  have e : (G \ A).card = G.card - j := by rw [card_sdiff_of_subset h1, h2]
  rw [← e, ← card_powersetCard]
  refine card_le_card_of_injOn (fun B => A ∪ B) (fun B hB => ?_) (fun B hB B' hB' h => ?_)
  · obtain ⟨h3, h4⟩ := mem_powersetCard.mp (mem_coe.mp hB)
    have hd : Disjoint A B := disjoint_sdiff.mono_right h3
    have h5 : (A ∪ B).card = l := by rw [card_union_of_disjoint hd, h2, h4]; omega
    have h6 : A ∪ B ∈ M := hM _ (union_subset h1 (h3.trans sdiff_subset)) h5 subset_union_left
    exact mem_coe.mpr (mem_filter.mpr ⟨h6, subset_union_left⟩)
  · have d1 : Disjoint A B := disjoint_sdiff.mono_right (mem_powersetCard.mp (mem_coe.mp hB)).1
    have d2 : Disjoint A B' := disjoint_sdiff.mono_right (mem_powersetCard.mp (mem_coe.mp hB')).1
    have h : A ∪ B = A ∪ B' := h
    rw [← union_sdiff_cancel_left d1, h, union_sdiff_cancel_left d2]

theorem upper_dc {u v : ℕ} {Z M : Finset (Finset α)} (hu : ∀ A ∈ Z, u ≤ (M.filter fun Y => A ⊆ Y).card)
    (hv : ∀ Y ∈ M, (Z.filter fun A => A ⊆ Y).card ≤ v) : Z.card * u ≤ M.card * v := by
  have h1 : Z.card * u ≤ ∑ A ∈ Z, (M.filter fun Y => A ⊆ Y).card := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hu
  have h2 : ∑ Y ∈ M, (Z.filter fun A => A ⊆ Y).card ≤ M.card * v := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hv
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  simp only [card_filter]
  exact sum_comm

theorem upper_num (g z m : ℕ) {j l : ℕ} (hjl : j ≤ l) (h1 : z * (g - j).choose (l - j) ≤ m * l.choose j) :
    z * g.choose l ≤ m * g.choose j := by
  have h2 := Nat.choose_mul (n := g) (k := l) (s := j) hjl
  have h3 : z * g.choose l * l.choose j ≤ m * g.choose j * l.choose j :=
    calc z * g.choose l * l.choose j = z * (g.choose l * l.choose j) := by ring
      _ = z * (g - j).choose (l - j) * g.choose j := by rw [h2]; ring
      _ ≤ m * l.choose j * g.choose j := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 (Nat.choose_pos hjl)

theorem upper {G : Finset α} {j l : ℕ} (hjl : j ≤ l) {Z M : Finset (Finset α)} (hZ : ∀ A ∈ Z, A ⊆ G ∧ A.card = j)
    (hM : ∀ A ∈ Z, ∀ Y ⊆ G, Y.card = l → A ⊆ Y → Y ∈ M) (hM' : ∀ Y ∈ M, Y.card = l) :
    Z.card * G.card.choose l ≤ M.card * G.card.choose j := by
  refine upper_num _ _ _ hjl (upper_dc (fun A hA => upper_up hjl (hZ A hA).1 (hZ A hA).2 (hM A hA)) fun Y hY => ?_)
  rw [← hM' Y hY, ← card_powersetCard]
  exact card_le_card fun A hA => mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (hZ A (mem_filter.mp hA).1).2⟩

/-- the same with one more point `e`, for families `Z` of sets without `e` -/
theorem upper_succ {G : Finset α} {e : α} (he : e ∉ G) {j l : ℕ} (hjl : j < l) {Z M : Finset (Finset α)}
    (hZ : ∀ A ∈ Z, A ⊆ G ∧ A.card = j) (hM : ∀ A ∈ Z, ∀ Y ⊆ insert e G, Y.card = l → A ⊆ Y → Y ∈ M) (hM' : ∀ Y ∈ M, Y.card = l) :
    Z.card * (G.card + 1).choose l ≤ M.card * G.card.choose j := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have h1 := upper (l := l + 1) hjl.le (M := M.filter (e ∉ ·)) hZ (fun A hA Y hY hc hAY =>
    mem_filter.mpr ⟨hM A hA Y (hY.trans (subset_insert _ _)) hc hAY, fun h => he (hY h)⟩) fun Y hY => hM' Y (mem_filter.mp hY).1
  have h2 := upper (G := G) (l := l) (by omega) (M := (M.filter (e ∈ ·)).image fun Y => Y.erase e) hZ (fun A hA Y hY hc hAY => by
      have h3 : e ∉ Y := fun h => he (hY h)
      exact mem_image.mpr ⟨insert e Y, mem_filter.mpr ⟨hM A hA _ (insert_subset_insert _ hY) (by rw [card_insert_of_notMem h3, hc])
        (hAY.trans (subset_insert _ _)), mem_insert_self _ _⟩, erase_insert h3⟩) (fun Y hY => by
      obtain ⟨Y', h3, rfl⟩ := mem_image.mp hY
      obtain ⟨h4, h5⟩ := mem_filter.mp h3
      rw [card_erase_of_mem h5, hM' _ h4]; rfl)
  have h3 : ((M.filter (e ∈ ·)).image fun Y => Y.erase e).card ≤ (M.filter (e ∈ ·)).card := card_image_le
  have h4 := card_filter_add_card_filter_not (s := M) (fun Y => e ∈ Y)
  rw [Nat.choose_succ_succ, mul_add, ← h4, add_mul]
  have := Nat.mul_le_mul_right (G.card.choose j) h3
  simp only [Nat.succ_eq_add_one] at *
  omega
end Ma
