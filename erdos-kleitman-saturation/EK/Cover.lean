module
public import EK.Gains
public import EK.Dispatch
@[expose] public section

open Finset
namespace EK.SliceProof
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)} {U K T D : Finset (Fin r)}
variable {j : Fin r} {s : Sample V r}

def test (P : Blocks V r) (F : Finset (Finset V)) (q : Fin r → Rule) (z : Fin r → ℕ) :=
  (∀ i, (q i).accept (z i)) ∧ ∃ W ∈ F, ∀ i, count P W i ≤ (q i).need (z i)

noncomputable def gate (P : Blocks V r) (F : Finset (Finset V)) (w : ℕ)
    (U : Finset (Fin r)) (j : Fin r) (K T D : Finset (Fin r)) :=
  if 2^w ≤ gain P j K T D then cell P (test P F (rules P j K T D)) U univ else ∅

theorem cost (hr : 10000000 ≤ r) (hl : Large P r) (hv : Valid P F)
    (w : ℕ) (U : Finset (Fin r)) (j : Fin r) (K T D : Finset (Fin r)) :
    2^w * (gate P F w U j K T D).card ≤ 2 * (foldedWins P F).card := by
  unfold gate
  split
  next hw =>
    rw [folded_law]
    refine (Nat.mul_le_mul hw (card_le_card ?_)).trans (trial_bound hv (by omega) (rules P j K T D) ?_)
    · intro X hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    intro i
    have hn := hl i
    unfold rules
    split
    · exact pay_plain _ _
    split
    · exact pay_unlucky _ (by omega) hn
    split
    · exact pay_very _ _ (by omega)
    split
    · exact pay_marked _ _ (by omega)
    · exact pay_normal _ (by omega) hn
  next => simp

theorem entry (hr : 10000000 ≤ r) (hl : Large P r) (hv : Valid P F)
    (hm : s.1 ∉ F) (hu : ∀ i, high P s i ↔ i ∈ U) (hj : j ∈ U)
    {w : ℕ} (hw : 2^w ≤ gain P j K T D)
    (hk : ∀ i ∈ K, i ∉ T → 3 * count P s.1 i < (P.B i).card)
    (ht : ∀ i ∈ T, 1000000000 * count P s.1 i ≤ (P.B i).card)
    (hd : ∀ i ∈ D, i ∈ U ∧ ¬ Good P s.1 i) :
    s ∈ gate P F w U j K T D := by
  have high_count (i) (hi : i ∈ U) : (P.B i).card ≤ 2 * count P s.1 i := by
    have h := (hu i).mpr hi
    unfold high at h
    omega
  have high_eq (i) (hi : i ∈ U) : folded P s.1 i = (P.B i).card - count P s.1 i := by
    have := high_count i hi
    unfold folded
    omega
  have hne : s.1.Nonempty := by
    have h := high_count j hj
    have := hl j
    have hh : count P s.1 j ≤ s.1.card := card_le_card inter_subset_left
    exact card_pos.mp (by omega)
  obtain ⟨W,hW,hwD,hcap⟩ := hv.half_residual hne hm j
  rw [gate,if_pos hw]
  refine mem_cell.mpr ⟨⟨?_,W,hW,?_⟩,fun i _ => hu i⟩
  · intro i
    have hfo : folded P s.1 i ≤ count P s.1 i := min_le_left _ _
    unfold rules
    split
    · trivial
    split
    next hi =>
      obtain ⟨h₁,h₂⟩ := hd i hi
      rw [high_eq i h₁]
      exact Nat.lt_of_not_ge h₂
    split
    next hi =>
      have := ht i hi
      change 1000000000 * folded P s.1 i ≤ _
      omega
    next h =>
      split
      next hi =>
        have := hk i hi h
        change 3 * folded P s.1 i < _
        omega
      · trivial
  · intro i
    unfold rules
    split
    next h =>
      subst i
      have hc : count P s.1 j + count P W j ≤ (P.B j).card := by
        rw [← count_union hwD]
        exact card_le_card inter_subset_right
      rw [high_eq j hj]
      change count P W j ≤ (P.B j).card - count P s.1 j
      omega
    next h =>
      have hc := hcap i h
      split
      next hi =>
        have := high_count i (hd i hi).1
        change count P W i ≤ (P.B i).card / 3
        omega
      split
      · change count P W i ≤ (P.B i).card / 2
        omega
      split
      · change count P W i ≤ (P.B i).card / 2
        omega
      · have hfo : folded P s.1 i ≤ count P s.1 i := min_le_left _ _
        simp only [normal]
        split <;> omega

end EK.SliceProof
