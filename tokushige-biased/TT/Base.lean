module

public import TT.Small

@[expose] public section

/-! Sorted supports, adapted from the companion two-point proof, the two-point module Base. -/
namespace TT.Six
open Finset Cells
noncomputable section
variable {F : Rows} {i j k : Fin 3}

theorem small (hc : UnionBound 3 F) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, Downward (F i)) (hr : ∀ i, Right (F i))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : len (F i) ≤ 1)
    (hj : len (F i) ≤ len (F j)) (hk : len (F i) ≤ len (F k)) :
    val6 (F i) + val6 (F j) + val6 (F k) < 3 := by
  have hem (l) : ∅ ∈ F l := by
    obtain ⟨X,hX⟩ := hne l
    exact hd l X hX _ (empty_subset _)
  let a := len (F i)
  have ha : a ≤ 1 := hi
  have hm : suffix a ∈ F i := by
    rcases Nat.eq_zero_or_pos a with h|h
    · rw [h,show suffix 0 = ∅ by decide +kernel]
      exact hem i
    rw [show a = 1 by omega,show suffix 1 = {5} by decide +kernel]
    exact supplied (hr i) (show 1 ≤ len (F i) from h) (by decide +kernel)
  have hu (X) (hx : X ∈ F j) (Y) (hy : Y ∈ F k) : (X ∪ suffix a ∪ Y).card ≤ 3 := by
    let W := fun l => if l = i then suffix a else if l = j then X else Y
    have hw : ∀ l, W l ∈ F l := by
      intro l
      rcases (show l=i ∨ l=j ∨ l=k by omega) with rfl|rfl|rfl
      · simpa [W] using hm
      · simpa [W,hij.symm] using hx
      · simpa [W,hik.symm,hjk.symm] using hy
    apply le_trans _ (hc W hw)
    apply card_le_card
    intro x h
    simp only [mem_union] at h
    rcases h with (h|h)|h
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [W,hij.symm] using h⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [W] using h⟩
    exact mem_biUnion.mpr ⟨k,mem_univ _,by simpa [W,hik.symm,hjk.symm] using h⟩
  have he : F i ⊆ cube a := cube_sub (hd i) (hr i) le_rfl
  by_cases ht : ∃ X ∈ F j, 3 ≤ (X ∪ suffix a).card
  · rw [add_right_comm]
    exact high ha hk he (hd k) (hr k) hu (hem k) ht
  by_cases hs : ∃ X ∈ F k, 3 ≤ (X ∪ suffix a).card
  · exact high ha hj he (hd j) (hr j) (fun X hx Y hy => by
      simpa only [union_comm,union_assoc,union_left_comm] using hu Y hy X hx) (hem j) hs
  push Not at ht hs
  rcases Nat.eq_zero_or_pos a with h|h
  · rw [h,show suffix 0 = ∅ by decide +kernel] at ht hs
    simp only [union_empty] at ht hs
    have ht' := pairs (partner_pair hc hne hjk) (hem j) (hem k)
      (fun X hx => Nat.le_of_lt_succ (ht X hx)) (fun X hx => Nat.le_of_lt_succ (hs X hx))
    rw [h] at he
    have h0 : val6 (F i) ≤ 5583/10000 := by simpa [val6] using test_bound c0 he
    linarith only [ht',h0]
  rw [show a = 1 by omega] at he ht hs
  have hj' : F j ⊆ cap 1 := fun X hx => mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (ht X hx)⟩
  have hk' : F k ⊆ cap 1 := fun X hx => mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ (hs X hx)⟩
  unfold val6
  linarith only [test_bound c1 he,test_bound d5 hj',test_bound d5 hk']

theorem tied {G : Family 6} (hg : Common (fun _ => G)) (hs : ∀ i, F i ⊆ G)
    (hv : 3 ≤ value 6 F) : Common F := by
  have he (i) : F i = G := by
    apply Subset.antisymm (hs i)
    by_contra h
    have ht := total_strict (x := fun i => mass Q (F i)) (y := fun _ => mass Q G)
      (epos 6) (fun _ => mass_nonneg Q_pos.le Q_lt_one.le _)
      (fun j => mass_mono Q_pos Q_lt_one (hs j))
      (j := i) (mass_strict Q_pos Q_lt_one ⟨hs i,h⟩)
    exact ht.not_ge (hg.value_eq.le.trans hv)
  rw [funext he]
  exact hg

theorem ready : Ready 6 := by
  intro F hc hne hd hr hv
  change UnionBound 3 F at hc
  obtain ⟨i,j,k,hij,hjk,hs⟩ := order_three (fun l => -(len (F l):ℝ))
  have hall (l : Fin 3) : l=i ∨ l=j ∨ l=k := by
    by_contra! hn
    have h := hs (fun t => if t = l then 1 else 0)
    simp [hn.1.symm,hn.2.1.symm,hn.2.2.symm] at h
  have hdif : i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    (show ∀ i j k : Fin 3, (∀ l, l=i ∨ l=j ∨ l=k) → i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i j k hall
  obtain ⟨h1,h2,h3⟩ := hdif
  have hi : len (F i) ≤ len (F j) := by exact_mod_cast neg_le_neg_iff.mp hij
  have hj : len (F j) ≤ len (F k) := by exact_mod_cast neg_le_neg_iff.mp hjk
  have hk : len (F k) ≤ 6 := card_finset_fin_le _
  have hsum : 3 ≤ val6 (F i) + val6 (F j) + val6 (F k) :=
    hv.trans_eq (hs (fun l => val6 (F l)))
  by_cases hsmall : len (F i) ≤ 1
  · exact False.elim ((small hc hne hd hr h1 h2 h3 hsmall hi (hi.trans hj)).not_ge hsum)
  by_cases hstar : len (F k) ≤ 3
  · apply tied (G := ball {0,1,2} 0) ⟨0,by decide,{0,1,2},by decide,fun _ => rfl⟩ _ hv
    intro l X hx
    have hl : len (F l) ≤ 3 := by rcases hall l with rfl|rfl|rfl <;> omega
    have he : ∀ X : PointSet 6, X ⊆ suffix 3 → X ∈ ball {0,1,2} 0 := by decide +kernel
    exact he X ((contained (hd l) (hr l) hx).trans (suffix_mono hl))
  have ai := @allowed_sub F i j k hc hd hr h1 h2 h3
  have aj := @allowed_sub F j i k hc hd hr h1.symm h3 h2
  have ak := @allowed_sub F k i j hc hd hr h2.symm h3.symm h1
  by_cases hlow : len (F j) ≤ 2
  · exfalso
    unfold val6 at hsum
    have si : F i ⊆ cube 2 := cube_sub (hd i) (hr i) (by omega)
    have sj : F j ⊆ cube 2 := cube_sub (hd j) (hr j) (by omega)
    have sk : F k ⊆ allowed 6 2 2 := by apply ak <;> omega
    linarith only [hsum,test_bound c2 si,test_bound c2 sj,test_bound j2 sk]
  by_cases hmid : len (F j) = 3
  · exfalso
    unfold val6 at hsum
    have si : F i ⊆ allowed 3 2 4 := by apply ai <;> omega
    have sj : F j ⊆ allowed 3 2 4 := by apply aj <;> omega
    have sk : F k ⊆ allowed 6 2 3 := by apply ak <;> omega
    linarith only [hsum,test_bound j3 si,test_bound j3 sj,test_bound k3 sk]
  by_cases hlast : len (F i) = 2
  · exfalso
    unfold val6 at hsum
    have si : F i ⊆ cube 2 := cube_sub (hd i) (hr i) (by omega)
    have sj : F j ⊆ allowed 6 2 4 := by apply aj <;> omega
    have sk : F k ⊆ allowed 6 2 4 := by apply ak <;> omega
    linarith only [hsum,test_bound c2 si,test_bound j4 sj,test_bound j4 sk]
  apply tied (G := ball univ 1) ⟨1,le_rfl,univ,by simp,fun _ => rfl⟩ _ hv
  intro l
  apply Subset.trans _ six_tie
  rcases hall l with rfl|rfl|rfl
  · apply ai <;> omega
  · apply aj <;> omega
  · apply ak <;> omega

end
end TT.Six
