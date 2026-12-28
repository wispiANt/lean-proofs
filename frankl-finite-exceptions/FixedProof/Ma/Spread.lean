module

public import FixedProof.Ma.Stage

@[expose] public section

/-! Ma, arXiv:2612.29659, proof of Lemma 4.1: distributing points of `T` and right-shifting repeated points. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- as many points of `Z` as possible, disjointly, at most `c i` to the entry `i` -/
theorem distribute {ι α : Type*} [DecidableEq ι] [DecidableEq α] (J : Finset ι) (c : ι → ℕ) :
    ∀ Z : Finset α, ∃ Q : ι → Finset α, (∀ i, Q i ⊆ Z ∧ (Q i).card ≤ c i) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      (∀ i ∉ J, Q i = ∅) ∧ min (∑ i ∈ J, c i) Z.card ≤ ∑ i ∈ J, (Q i).card := by
  induction J using Finset.induction_on with
  | empty => exact fun Z => ⟨fun _ => ∅, fun i => ⟨empty_subset _, by simp⟩, fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl, by simp⟩
  | @insert j J hj ih =>
    intro Z
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (min_le_right (c j) Z.card)
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih (Z \ A)
    refine ⟨Function.update Q j A, fun i => ?_, fun i i' hii => ?_, fun i hi => ?_, ?_⟩
    · by_cases h : i = j
      · subst h; rw [Function.update_self]; exact ⟨hA, by omega⟩
      · rw [Function.update_of_ne h]; exact ⟨(h1 i).1.trans sdiff_subset, (h1 i).2⟩
    · have dA : ∀ l, Disjoint (Q l) A := fun l => disjoint_sdiff_self_left.mono_left (h1 l).1
      by_cases h : i = j
      · subst h; rw [Function.update_self, Function.update_of_ne hii.symm]; exact (dA i').symm
      · by_cases h' : i' = j
        · subst h'; rw [Function.update_self, Function.update_of_ne h]; exact dA i
        · rw [Function.update_of_ne h, Function.update_of_ne h']; exact h2 i i' hii
    · rw [mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1]; exact h3 i hi.2
    · have h5 : ∑ i ∈ J, (Function.update Q j A i).card = ∑ i ∈ J, (Q i).card := sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
      rw [sum_insert hj, sum_insert hj, Function.update_self, h5]
      rw [card_sdiff_of_subset hA] at h4
      omega

namespace Stage
variable {e : Fin n} {D : Family n}

theorem card_T (S : Stage r t m p s e D) : (insert e (Tp p e)).card = r := by
  rw [card_insert_of_notMem e_nT, S.card_Tp]; have := S.G.hr; omega

theorem PTe (S : Stage r t m p s e D) : Disjoint (seg n p) (insert e (Tp p e)) := disjoint_left.mpr fun _ h1 h2 => (P_lt h1 h2 S).ne rfl

theorem seg_split (S : Stage r t m p s e D) {x : Fin n} (h : x ∈ seg n m) : x ∈ seg n p ∨ x ∈ insert e (Tp p e) := by
  have h1 := mem_seg.mp h; have := S.G.he
  rw [mem_insert, mem_Tp, mem_seg, Fin.ext_iff]; omega

/-- keep one occurrence of every point of `[p]` and move the others to unused points of `T` -/
theorem spread (S : Stage r t m p s e D) : ∀ (k : ℕ) (f : Fin r → PointSet n), (∀ i, f i ∈ D) →
    (∀ x ∈ insert e (Tp p e), ∀ i j, x ∈ f i → x ∈ f j → i = j) → (insert e (Tp p e) \ univ.biUnion f).card = k →
    ∃ f' : Fin r → PointSet n, (∀ i, f' i ∈ D) ∧
      min ((univ.biUnion f ∩ seg n p).card + r) (∑ i, (f i).card) ≤ (univ.biUnion f').card := by
  intro k
  induction k with
  | zero =>
    intro f hf _ hk
    have h1 : insert e (Tp p e) ⊆ univ.biUnion f := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    refine ⟨f, hf, (min_le_left _ _).trans ?_⟩
    have h2 : (univ.biUnion f ∩ seg n p) ∪ insert e (Tp p e) ⊆ univ.biUnion f := union_subset inter_subset_left h1
    have h3 := card_le_card h2
    rwa [card_union_of_disjoint (S.PTe.mono_left inter_subset_right), S.card_T] at h3
  | succ k ih =>
    intro f hf hT hk
    by_cases hS : ∑ i, (f i).card ≤ (univ.biUnion f).card
    · exact ⟨f, hf, (min_le_right _ _).trans hS⟩
    obtain ⟨i, j, hij, x, hxi, hxj⟩ : ∃ i j, i ≠ j ∧ ∃ x, x ∈ f i ∧ x ∈ f j := by
      by_contra hn
      push Not at hn
      refine hS (le_of_eq (card_biUnion fun i _ j _ h => disjoint_left.mpr fun x hx => hn i j h x hx).symm)
    have hxP : x ∈ seg n p := (S.seg_split (S.G.sub _ (hf i) hxi)).resolve_right fun h => hij (hT x h i j hxi hxj)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (insert e (Tp p e) \ univ.biUnion f).card by omega)
    obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
    have hyf : ∀ l, y ∉ f l := fun l h => hy2 (mem_union'.mpr ⟨l, h⟩)
    have hU := S.in_shift (hf i) hxi hxP hy1 (hyf i)
    have hyP : y ∉ seg n p := fun h => disjoint_left.mp S.PTe h hy1
    have un : univ.biUnion (Function.update f i (insert y ((f i).erase x))) = insert y (univ.biUnion f) := by
      ext w
      rw [mem_upd, mem_insert, mem_insert, mem_erase, mem_union']
      constructor
      · rintro ((h | h) | ⟨l, _, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, h.2⟩
        · exact Or.inr ⟨l, h⟩
      · rintro (h | ⟨l, h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hw : w = x
          · exact Or.inr ⟨j, hij.symm, hw ▸ hxj⟩
          · by_cases hl : l = i
            · exact Or.inl (Or.inr ⟨hw, hl ▸ h⟩)
            · exact Or.inr ⟨l, hl, h⟩
    obtain ⟨f', h1, h2⟩ := ih (Function.update f i (insert y ((f i).erase x))) (Good.upd_mem hf i hU) (fun w hw a b ha hb => by
        have key : ∀ l, w ∈ Function.update f i (insert y ((f i).erase x)) l → (w = y ∧ l = i) ∨ w ∈ f l := fun l h => by
          by_cases hl : l = i
          · subst hl; rw [Function.update_self] at h
            rcases mem_insert.mp h with h | h
            · exact Or.inl ⟨h, rfl⟩
            · exact Or.inr (mem_of_mem_erase h)
          · rw [Function.update_of_ne hl] at h; exact Or.inr h
        rcases key a ha with ⟨h3, h4⟩ | h3 <;> rcases key b hb with ⟨h5, h6⟩ | h5
        · rw [h4, h6]
        · exact absurd (h3 ▸ h5) (hyf b)
        · exact absurd (h5 ▸ h3) (hyf a)
        · exact hT w hw a b h3 h5) (by
        rw [un, sdiff_insert, card_erase_of_mem hy]; omega)
    refine ⟨f', h1, le_trans (le_of_eq ?_) h2⟩
    rw [un, insert_inter_of_notMem hyP]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, card_insert_of_notMem fun h => hyf l (mem_of_mem_erase h), card_erase_add_one hxi]
    · rw [Function.update_of_ne hl]

end Stage
end Ma
