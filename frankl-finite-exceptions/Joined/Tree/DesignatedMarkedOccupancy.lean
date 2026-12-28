module

public import Joined.Tree.DesignatedBranchTiltedLaw
public import Joined.Tree.MarkedNonrootTilt

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree


/-- A node receives exactly the first-slot marks whose recipient
falls in its row interval. The count uses the actual cyclic offset
and every ordinary slot follows the marked slots. -/
theorem cyclic_marked_repeat_count {N slots rows marks : ℕ}
    (label : Fin slots ↪ Fin N) (hrows : 0 < rows) (hmarks : marks ≤ slots)
    (start count : ℕ) :
    (((univ.filter (fun j : Fin slots => j.val < marks)).map label) ∩
      cyclicIntervalLabels (rows := rows) label start count).card =
      (receivedSlots 0 marks rows (Ico start (start+count))).card := by
  let S := (univ : Finset (Fin slots)).filter
    (fun j => j.val < marks ∧ j.val%rows ∈ Ico start (start+count))
  let val : Fin slots ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hslot : (univ.filter (fun j : Fin slots => j.val < marks)).map label ∩
      cyclicIntervalLabels (rows := rows) label start count = S.map label := by
    ext x
    simp only [S,mem_inter,mem_map,mem_filter,mem_univ,true_and,cyclicIntervalLabels,
      recipientIndexInterval,cyclicRecipientLabels,mem_biUnion,mem_Ico]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,i,hi,b,hb,he⟩
      have hab := label.injective he
      subst b
      exact ⟨a,⟨ha,by omega⟩,rfl⟩
    · rintro ⟨a,⟨ha,hi⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,⟨a.val%rows,Nat.mod_lt _ hrows⟩,hi,a,rfl,rfl⟩
  have hnum : S.map val = receivedSlots 0 marks rows (Ico start (start+count)) := by
    ext x
    simp only [S,val,receivedSlots,zero_add,mem_map,mem_filter,mem_univ,true_and,mem_Ico,zero_le]
    constructor
    · rintro ⟨a,⟨ha,hi⟩,rfl⟩
      exact ⟨ha,hi⟩
    · intro h
      exact ⟨⟨x,h.1.trans_le hmarks⟩,h,rfl⟩
  rw [hslot,card_map,← hnum,card_map]

/-- Apply the likelihood estimate on the actual outside receiver
interval. The size and the weight variance are in the outside
part's own units. -/
theorem cyclic_outside_likelihood_budget {N slots rows marks r b g L : ℕ}
    (label : Fin slots ↪ Fin N) (hrows : 0 < rows) (hmarks : marks ≤ slots)
    (start : ℕ) (hb : 0 < b) (hr : 0 < r) (htop : r ≤ 3*rows) (hmr : marks ≤ r)
    (hg : 96 ≤ g) (hsize : 5*b ≤ 3*r) (hL : 20*L ≤ g) (hN : 19*(r*g) ≤ 20*N)
    (a : Fin N → ℝ) (ha : ∀ x, 0 ≤ a x) (σ D : ℝ) (hσ : 0 ≤ σ) (hD : 0 ≤ D)
    (hosc : ∀ x y, 128*σ*|a x-a y| ≤ D) :
    let T := (univ.filter (fun j : Fin slots => j.val < marks)).map label
    let R := cyclicIntervalLabels (rows := rows) label start b
    let i := (T∩R).card
    let w (x : Fin N) := 1+σ*(g : ℝ)*a x
    let C := 64*12*(1+Real.exp D+D)*16^2
    let Q (S : Row N) := Real.exp (logCellLikelihood univ w (T.card-i) i S)
    (𝔼 S ∈ slice N (b*(g+L)), (Q S/smean univ (b*(g+L)) Q-1)^2) ≤
      Real.exp (C*b*(σ^2*(∑ x,(a x)^2)/(r : ℝ)))-1 := by
  intro T R i w C Q
  let I := Ico start (start+b)
  have hc : I.card = b := by simp [I]
  have hI : I.Nonempty := card_pos.mp (hc.symm ▸ hb)
  have hT : T.card = marks := by
    have he : univ.map (Fin.castLEEmb hmarks) = (univ : Finset (Fin slots)).filter (fun j => j.val < marks) := by
      ext x
      simp only [mem_map,mem_univ,true_and,mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        exact j.isLt
      · intro hx
        exact ⟨⟨x.val,hx⟩,Fin.ext rfl⟩
    change ((univ.filter (fun j : Fin slots => j.val < marks)).map label).card = marks
    rw [← he,card_map,card_map,card_univ,Fintype.card_fin]
  have hib : i ≤ (receivedSlots 0 marks rows I).card :=
    (cyclic_marked_repeat_count label hrows hmarks start b).le
  have hiT : i ≤ T.card := card_le_card inter_subset_left
  have hparts : T.card-i+i = marks := (Nat.sub_add_cancel hiT).trans hT
  exact marked_nonroot_likelihood_second_moment (k := b*(g+L))
    I hc hI htop (by rwa [hparts]) (by rwa [hparts]) hr hg hsize hL hN
    (Nat.mul_le_mul_left _ (by omega)) le_rfl a ha σ D hσ hD hosc

end WindowTree
