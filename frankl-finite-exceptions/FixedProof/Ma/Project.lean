module

public import FixedProof.Ma.Order

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 4.1: the projected family `A` on `[p]` is admissible. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- `R_x^*`: `R_x`, or the last point when `R_x` is empty -/
def star (e : Fin n) (R : PointSet n) : PointSet n := if R = ∅ then {e} else R

/-- Ma's condition for a core `X` to belong to `A` -/
def InA (n d p s : ℕ) (e : Fin n) (D : Family n) (R Z : ℕ → PointSet n) (X : PointSet n) : Prop :=
  0 < wt n d p X.card ∧ (s ≤ X.card → X ∪ star e (R X.card) ∈ D) ∧
  (X.card < s → ∀ Y ⊆ Z X.card, Y.card ≤ s - X.card → X ∪ Y ∈ D)

open Classical in
noncomputable def AA (d p s : ℕ) (e : Fin n) (D : Family n) (R Z : ℕ → PointSet n) : Family n :=
  (seg n p).powerset.filter (InA n d p s e D R Z)

theorem mem_AA {e : Fin n} {D : Family n} {R Z : ℕ → PointSet n} {X : PointSet n} :
    X ∈ AA d p s e D R Z ↔ X ⊆ seg n p ∧ InA n d p s e D R Z X := by simp [AA]

namespace Stage
variable {e : Fin n} {D : Family n}

theorem adm_AA (S : Stage r t m p s e D) (h2 : n + 3 ≤ 2 * d + t + r) {R Z : ℕ → PointSet n}
    (subR : ∀ x, R x ⊆ insert e (Tp p e)) (subZ : ∀ x, Z x ⊆ insert e (Tp p e)) (mono : ∀ x y, x ≤ y → Z y ⊆ Z x)
    (fill : ∀ x y, r ≤ (R x ∪ Z y).card + (n - p - (d - x) - (d - y))) : Adm r t p (AA d p s e D R Z) := by
  have hr := S.G.hr; have ht := S.G.ht; have hs := S.hs; have hpe := S.p_eq; have hm := S.hm; have hpm := S.hp
  refine ⟨fun X hX => (mem_AA.mp hX).1, fun X₀ hX₀ => ?_⟩
  by_contra hP
  push Not at hP
  have hrs : r * s = r * (s - 1) + r := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  -- a large entry
  obtain ⟨a, ha⟩ : ∃ a, s ≤ (X₀ a).card := by
    by_contra hn
    push Not at hn
    have h1 : (univ.biUnion X₀).card ≤ ∑ i, (X₀ i).card := card_biUnion_le
    have h3 : ∑ i, (X₀ i).card ≤ ∑ _i : Fin r, (s - 1) := sum_le_sum fun i _ => by have := hn i; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    omega
  -- replace the empty entries by it
  obtain ⟨X, hX, hU, hne, hXa⟩ : ∃ X : Fin r → PointSet n, (∀ i, X i ∈ AA d p s e D R Z) ∧ univ.biUnion X = univ.biUnion X₀ ∧
      (∀ i, 1 ≤ (X i).card) ∧ X a = X₀ a := by
    refine ⟨fun i => if X₀ i = ∅ then X₀ a else X₀ i, fun i => ?_, ?_, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> exact hX₀ _
    · ext w; rw [mem_union', mem_union']
      constructor
      · rintro ⟨i, hi⟩; split_ifs at hi
        · exact ⟨a, hi⟩
        · exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [ite_eq_right fun h => by rw [h] at hi; exact absurd hi (notMem_empty _)]; exact hi
    · dsimp only; split_ifs with h
      · omega
      · exact card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    · dsimp only; split_ifs <;> rfl
  rw [← hU] at hP
  have ha : s ≤ (X a).card := by rw [hXa]; exact ha
  have hXP : ∀ i, X i ⊆ seg n p := fun i => (mem_AA.mp (hX i)).1
  have big : ∀ i, s ≤ (X i).card → X i ∪ star e (R (X i).card) ∈ D := fun i => (mem_AA.mp (hX i)).2.2.1
  have small : ∀ i, (X i).card < s → ∀ Y ⊆ Z (X i).card, Y.card ≤ s - (X i).card → X i ∪ Y ∈ D := fun i => (mem_AA.mp (hX i)).2.2.2
  set Rx := star e (R (X a).card) with hRx
  have RxT : Rx ⊆ insert e (Tp p e) := by
    rw [hRx, star]; split_ifs
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · exact subR _
  have Rx1 : 1 ≤ Rx.card := by
    rw [hRx, star]; split_ifs with h
    · simp
    · exact card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have RxR : R (X a).card ⊆ Rx := by
    rw [hRx, star]; split_ifs with h
    · rw [h]; exact empty_subset _
    · exact Subset.rfl
  set J := univ.filter fun i => (X i).card < s with hJ
  have aJ : a ∉ J := fun h => by have := (mem_filter.mp h).2; omega
  -- the points given to the small entries
  obtain ⟨Zy, hZy, hZT, hy⟩ : ∃ Zy : PointSet n, (∀ i ∈ J, Zy ⊆ Z (X i).card) ∧ Zy ⊆ insert e (Tp p e) ∧
      (J.Nonempty → ∃ j ∈ J, Zy = Z (X j).card) := by
    rcases J.eq_empty_or_nonempty with h | h
    · exact ⟨∅, fun _ _ => empty_subset _, empty_subset _, fun h' => absurd h' (by rw [h]; exact not_nonempty_empty)⟩
    · obtain ⟨j, hj, hmax⟩ := exists_max_image J (fun i => (X i).card) h
      exact ⟨Z (X j).card, fun i hi => mono _ _ (hmax i hi), subZ _, fun _ => ⟨j, hj, rfl⟩⟩
  obtain ⟨Q, q1, q2, q3, q4⟩ := distribute J (fun i => s - (X i).card) (Zy \ Rx)
  have Qa : Q a = ∅ := q3 a aJ
  have QT : ∀ i, Q i ⊆ insert e (Tp p e) := fun i => (q1 i).1.trans (sdiff_subset.trans hZT)
  let E : Fin r → PointSet n := fun i => if i = a then Rx else Q i
  have ET : ∀ i, E i ⊆ insert e (Tp p e) := fun i => by simp only [E]; split_ifs; exacts [RxT, QT i]
  have dP : ∀ i j, Disjoint (X i) (E j) := fun i j => S.PTe.mono (hXP i) (ET j)
  have fD : ∀ i, X i ∪ E i ∈ D := fun i => by
    simp only [E]
    split_ifs with h
    · rw [h]; exact big a ha
    · by_cases hi : (X i).card < s
      · refine small i hi _ ((q1 i).1.trans (sdiff_subset.trans (hZy i (mem_filter.mpr ⟨mem_univ _, hi⟩)))) (q1 i).2
      · rw [q3 i fun h' => hi (mem_filter.mp h').2]
        exact S.G.down _ (big i (by omega)) _ (union_subset_union_right (empty_subset _))
  obtain ⟨f', f1, f2⟩ := S.spread _ (fun i => X i ∪ E i) fD (fun x hx i j hi hj => by
    have key : ∀ l, x ∈ X l ∪ E l → x ∈ E l := fun l hl => (mem_union.mp hl).resolve_left fun h => disjoint_left.mp S.PTe (hXP l h) hx
    have hi := key i hi; have hj := key j hj
    by_contra hij
    simp only [E] at hi hj
    split_ifs at hi hj with h1 h2 h2
    · exact hij (h1.trans h2.symm)
    · exact (mem_sdiff.mp ((q1 j).1 hj)).2 hi
    · exact (mem_sdiff.mp ((q1 i).1 hi)).2 hj
    · exact disjoint_left.mp (q2 i j hij) hi hj) rfl
  have f3 := S.G.cov f' f1
  have f4 : (univ.biUnion fun i => X i ∪ E i) ∩ seg n p = univ.biUnion X := by
    ext w
    rw [mem_inter, mem_union', mem_union']
    constructor
    · rintro ⟨⟨i, hi⟩, hw⟩
      exact ⟨i, (mem_union.mp hi).resolve_right fun h => disjoint_left.mp S.PTe hw (ET i h)⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨i, mem_union_left _ hi⟩, hXP i hi⟩
  have f5 : ∑ i, (X i ∪ E i).card = ∑ i, (X i).card + (Rx.card + ∑ i ∈ J, (Q i).card) := by
    rw [sum_congr rfl fun i _ => card_union_of_disjoint (dP i i), sum_add_distrib, ← add_sum_erase univ (fun i => (E i).card) (mem_univ a)]
    have h1 : E a = Rx := by simp only [E, ite_true]
    have h3 : ∑ i ∈ univ.erase a, (E i).card = ∑ i ∈ univ.erase a, (Q i).card := sum_congr rfl fun i hi => by
      simp only [E]; rw [ite_eq_right (mem_erase.mp hi).1]
    have h4 : ∑ i ∈ J, (Q i).card = ∑ i ∈ univ.erase a, (Q i).card :=
      sum_subset (fun i hi => mem_erase.mpr ⟨fun h => aJ (h ▸ hi), mem_univ _⟩) fun i _ hi => by rw [q3 i hi, card_empty]
    rw [h1, h3, h4]
  rw [f4, f5] at f2
  have hS : (univ.biUnion X).card ≤ ∑ i, (X i).card := card_biUnion_le
  by_cases hc : ∑ i ∈ J, (s - (X i).card) ≤ (Zy \ Rx).card
  · have h1 : ∑ i ∈ J, (s - (X i).card) = ∑ i, (s - (X i).card) := by
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have : ¬ (X i).card < s := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
    have h3 : r * s ≤ ∑ i, (X i).card + ∑ i, (s - (X i).card) := by
      rw [← sum_add_distrib]
      calc r * s = ∑ _i : Fin r, s := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun i _ => by omega
    rw [h1] at q4 hc
    rw [min_eq_left hc] at q4
    omega
  · rw [min_eq_right (by omega)] at q4
    have hJn : J.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hc; omega
    obtain ⟨j, hj, rfl⟩ := hy hJn
    have hja : j ≠ a := fun h => aJ (h ▸ hj)
    have h3 := fill (X a).card (X j).card
    have h4 : (R (X a).card ∪ Z (X j).card).card ≤ Rx.card + (Z (X j).card \ Rx).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
      exact card_le_card (union_subset_union_left RxR)
    have h5 : (X a).card + ((X j).card + (r - 2)) ≤ ∑ i, (X i).card := by
      rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase (univ.erase a) _ (mem_erase.mpr ⟨hja, mem_univ j⟩)]
      refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
      calc r - 2 = ∑ _i ∈ (univ.erase a).erase j, 1 := by
            rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hja, mem_univ j⟩), card_erase_of_mem (mem_univ a), card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]; omega
        _ ≤ _ := sum_le_sum fun i _ => hne i
    have h6 := (wt_pos_iff.mp (mem_AA.mp (hX a)).2.1)
    have h7 := (wt_pos_iff.mp (mem_AA.mp (hX j)).2.1)
    have := S.pn
    omega

end Stage
end Ma
