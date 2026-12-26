module

public import FranklWangUniform.MiddleEstimate
public import FranklWangUniform.Averages
public import FranklWangUniform.FailureCount

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section

variable {n i j : ℕ} {Q A Y : Finset (Fin n)} {F : Family n} {p : EndpointParameters}

theorem density_step (hm : IncreasingOn Q F) (hj : j < Q.card) :
    density Q j F ≤ density Q (j+1) F := by
  have h : (F ∩ Q.powersetCard j).card * (Q.card-j) ≤
      (F ∩ Q.powersetCard (j+1)).card * (j+1) := by
    rw [← deletion_count]
    have sub : F ∩ Q.powersetCard (j+1) ⊆ Q.powersetCard (j+1) := inter_subset_right
    rw [← sum_subset sub (f := fun Y => (Y.filter fun v => Y.erase v ∈ F).card) (by
      intro Y hy hn
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro v hv
      exact hn (mem_inter.mpr ⟨hm _ (mem_filter.mp hv).2 _
        (mem_powersetCard.mp hy).1 (erase_subset _ _),hy⟩))]
    refine (sum_le_sum (g := fun _ => j+1) ?_).trans_eq (by simp)
    intro Y hy
    exact (card_le_card (filter_subset _ _)).trans_eq (mem_powersetCard.mp (mem_inter.mp hy).2).2
  have h₁ : (0 : ℚ) < Q.card.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have h₂ : (0 : ℚ) < Q.card.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  rw [density,density,div_le_div_iff₀ h₁ h₂]
  suffices (F ∩ Q.powersetCard j).card * Q.card.choose (j+1) ≤
      (F ∩ Q.powersetCard (j+1)).card * Q.card.choose j by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [mul_assoc,Nat.choose_succ_right_eq,mul_left_comm,mul_right_comm _ _ (j+1)]
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem score_le (hq : Q.card = p.q) (hm : IncreasingOn Q F) :
    localScore p Q F ≤ 2 * density Q p.l F + density Q (p.l+1) (cliqueLayer Q p.l F) := by
  have h (j) (hj : j ∈ penaltyRanks p) :
      penalty p j * density Q p.l F ≤ penalty p j * density Q j F := by
    apply mul_le_mul_of_nonneg_left _ (by unfold penalty; positivity)
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have hs : p.l ≤ j := by omega
    clear hj
    induction j, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      by_cases e : p.l = j
      · subst j; exact density_step hm (by rw [hq]; unfold EndpointParameters.q; omega)
      exact (ih (by omega) (by omega)).trans (density_step hm (by
        rw [hq]; unfold EndpointParameters.q; omega))
  have hs := sum_le_sum h
  rw [← sum_mul,TailData.penalty_sum] at hs
  unfold localScore
  linarith only [hs]

theorem clique_free (hq : Q.card = p.q) (hm : IncreasingOn Q F)
    (hi : PairwiseIntersecting 1 F) (he : cliqueLayer Q p.l F = ∅) :
    localScore p Q F ≤ 2 * p.l / (p.q : ℚ) := by
  have hl := p.one_le_l
  have hd := p.l_lt_d
  have h : (F ∩ Q.powersetCard p.l).card ≤ (Q.card-1).choose (p.l-1) := by
    apply ekr_on inter_subset_right _ (by rw [hq]; unfold EndpointParameters.q; omega)
    exact fun A ha B hb => hi A (mem_inter.mp ha).1 B (mem_inter.mp hb).1
  have e := Nat.add_one_mul_choose_eq (Q.card-1) (p.l-1)
  have hq' : p.l ≤ Q.card := by rw [hq]; unfold EndpointParameters.q; omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q.card),Nat.sub_add_cancel hl] at e
  have h₁ : (0 : ℚ) < Q.card.choose p.l := by exact_mod_cast Nat.choose_pos hq'
  have h₂ : (0 : ℚ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  have b : density Q p.l F ≤ p.l / (p.q : ℚ) := by
    rw [density,← hq,div_le_div_iff₀ h₁ h₂]
    exact_mod_cast (Nat.mul_le_mul_right Q.card h).trans_eq (by rw [mul_comm,e,mul_comm])
  refine (score_le hq hm).trans ?_
  rw [he,show density Q (p.l+1) ∅ = 0 by simp [density],add_zero,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem clique_hits (hi : PairwiseIntersecting 1 F)
    (hy : Y ∈ cliqueLayer Q j F) (ha : A ∈ F) : 2 ≤ (Y ∩ A).card := by
  obtain ⟨hm,hd⟩ := mem_filter.mp hy
  have hc := (mem_powersetCard.mp hm).2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
  have h := (hi _ (hd v hv) _ ha).trans
    (card_le_card (inter_subset_inter (erase_subset v Y) (Subset.refl A)))
  obtain ⟨w,hw⟩ := card_pos.mp h
  have he := hi _ (hd w (mem_inter.mp hw).1) _ ha
  have eq : Y.erase w ∩ A = (Y ∩ A).erase w := by ext; simp
  rw [eq,card_erase_of_mem hw] at he
  omega

theorem two_cliques (hi : PairwiseIntersecting 1 F)
    (hy : Y ∈ cliqueLayer Q j F) (ha : A ∈ cliqueLayer Q j F) : 3 ≤ (A ∩ Y).card := by
  obtain ⟨hm,hd⟩ := mem_filter.mp ha
  have hc := (mem_powersetCard.mp hm).2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
  have h := (clique_hits hi hy (hd v hv)).trans
    (card_le_card (inter_subset_inter (Subset.refl Y) (erase_subset v A)))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Y ∩ A).card by omega)
  have he := clique_hits hi hy (hd w (mem_inter.mp hw).2)
  rw [inter_comm] at he
  rw [inter_comm] at hw
  have eq : A.erase w ∩ Y = (A ∩ Y).erase w := by ext; simp
  rw [eq,card_erase_of_mem hw] at he
  omega

theorem small_score (hq : Q.card = p.q) (hm : IncreasingOn Q F)
    (hi : PairwiseIntersecting 1 F) (hl : p.l ≤ 2) :
    localScore p Q F ≤ 2 * p.l / (p.q : ℚ) := by
  by_cases h : cliqueLayer Q p.l F = ∅
  · exact clique_free hq hm hi h
  obtain ⟨Y,hy⟩ := nonempty_iff_ne_empty.mpr h
  have cy := (mem_powersetCard.mp (mem_filter.mp hy).1).2
  have u := two_cliques hi hy hy
  rw [inter_self] at u
  have el : p.l = 2 := by omega
  have sub : F ∩ Q.powersetCard p.l ⊆ Y.powersetCard p.l := by
    intro A ha
    obtain ⟨ha,hc⟩ := mem_inter.mp ha
    have ca := (mem_powersetCard.mp hc).2
    have e := clique_hits hi hy ha
    exact mem_powersetCard.mpr ⟨inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
      (by omega)),ca⟩
  have sub' : cliqueLayer Q p.l F ⊆ {Y} := by
    intro A ha
    have ca := (mem_powersetCard.mp (mem_filter.mp ha).1).2
    have h := two_cliques hi hy ha
    exact mem_singleton.mpr ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have cf := card_le_card sub
  have cg := card_le_card ((inter_subset_left (s₂ := Q.powersetCard (p.l+1))).trans sub')
  rw [card_powersetCard,cy,el] at cf
  rw [card_singleton,el] at cg
  have cf' : ((F ∩ Q.powersetCard 2).card : ℚ) ≤ 3 := by exact_mod_cast cf
  have cg' : ((cliqueLayer Q 2 F ∩ Q.powersetCard (2+1)).card : ℚ) ≤ 1 := by exact_mod_cast cg
  have hd := p.d_le_two_l
  have hd' := p.l_lt_d
  have cases : p.q = 5 ∨ p.q = 6 := by unfold EndpointParameters.q; omega
  refine (score_le hq hm).trans ?_
  rw [density,density,hq,el]
  rcases cases with e|e <;> rw [e] <;> norm_num [Nat.choose] <;> linarith

end
end FranklWangUniform.Local
