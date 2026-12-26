module

public import FranklWangUniform.Bound

@[expose] public section

namespace FranklWangUniform
open Finset Local
namespace Local
variable {n : ℕ} {p : EndpointParameters} {Q : Finset (Fin n)} {F : Family n}

theorem no_small_clique (hq : Q.card = p.q) (hi : PairwiseIntersecting 1 F)
    (hm : IncreasingOn Q F) (hl : p.l ≤ 2)
    (he : localScore p Q F = 2*p.l/(p.q : ℚ)) : cliqueLayer Q p.l F = ∅ := by
  by_contra h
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
  have h := he.ge.trans (score_le hq hm)
  rw [density,density,hq,el] at h
  rcases cases with e|e <;> rw [e] at h <;> norm_num [Nat.choose] at h <;> linarith

theorem small_equality (hq : Q.card = p.q) (hi : PairwiseIntersecting 1 F)
    (hm : IncreasingOn Q F) (hs : ShiftedIn Q F) (hl : p.l ≤ 2)
    (he : localScore p Q F = 2*p.l/(p.q : ℚ)) : p.d-p.l = 1 ∧ StarLayer Q F p.l := by
  have hc := no_small_clique hq hi hm hl he
  have h := he.ge.trans (score_le hq hm)
  rw [hc,density,density,hq] at h
  simp only [empty_inter,card_empty,Nat.cast_zero,zero_div,add_zero] at h
  have hd := p.d_le_two_l
  have hd' := p.l_lt_d
  have hq' : p.q = p.d+p.l := rfl
  have hd₀ := p.two_le_d
  have el := p.one_le_l
  by_cases h₁ : p.l = 1
  · have hq₁ : p.q = 3 := by omega
    norm_num [h₁,hq₁,Nat.choose] at h
    have hp : 0 < ((F ∩ Q.powersetCard 1).card : ℚ) := by linarith
    obtain ⟨A,ha⟩ := card_pos.mp (by exact_mod_cast hp : 0 < (F ∩ Q.powersetCard 1).card)
    obtain ⟨ha,hA⟩ := mem_inter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hA
    obtain ⟨x,rfl⟩ := card_eq_one.mp ca
    rw [h₁]
    refine ⟨by omega,star_layer_of_center hs (sa (mem_singleton_self _))
      ⟨_,mem_inter.mpr ⟨ha,hA⟩⟩ ?_ (by omega)⟩
    intro B hb
    constructor
    · intro hB
      obtain ⟨w,hw⟩ := card_pos.mp (hi _ ha _ hB)
      exact (mem_singleton.mp (mem_inter.mp hw).1) ▸ (mem_inter.mp hw).2
    exact fun e => hm _ ha _ (mem_powersetCard.mp hb).1 (singleton_subset_iff.mpr e)
  have h₂ : p.l = 2 := by omega
  have hi' : PairwiseIntersecting 1 (F ∩ Q.powersetCard 2) :=
    fun _ ha _ hb => hi _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1
  have hu := ekr_on inter_subset_right hi' (by omega)
  by_cases hd₄ : p.d = 4
  · have hq₄ : p.q = 6 := by omega
    have hp : penaltyRanks p = {3} := by rw [penaltyRanks,h₂,hd₄]; decide
    rw [localScore,hc] at he
    norm_num [hp,penalty,h₂,hd₄,density,hq,hq₄,Nat.choose] at he h
    rw [hq,hq₄] at hu
    norm_num [Nat.choose] at hu
    have hu' : ((F ∩ Q.powersetCard 2).card : ℚ) ≤ 5 := by exact_mod_cast hu
    have e : 3*((F ∩ Q.powersetCard 3).card : ℚ) = 20 := by linarith
    have e' : 3*(F ∩ Q.powersetCard 3).card = 20 := by exact_mod_cast e
    omega
  have hq₃ : p.q = 5 := by omega
  norm_num [h₂,hq₃,Nat.choose] at h
  have hp : 4 ≤ (F ∩ Q.powersetCard 2).card := by
    exact_mod_cast (show 4 ≤ ((F ∩ Q.powersetCard 2).card : ℚ) by linarith)
  obtain ⟨x,hx,hh,hh'⟩ := full_edges inter_subset_right hi' hp (by omega)
  rw [h₂]
  refine ⟨by omega,star_layer_of_center hs hx (card_pos.mp (by omega)) ?_ (by omega)⟩
  intro A ha
  refine ⟨fun h => hh _ (mem_inter.mpr ⟨h,ha⟩),?_⟩
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp ca
  intro e
  rcases mem_insert.mp e with rfl|e
  · exact (mem_inter.mp (hh' b (sa (by simp)) hab.symm)).1
  obtain rfl := mem_singleton.mp e
  rw [pair_comm]
  exact (mem_inter.mp (hh' a (sa (by simp)) hab)).1

end Local

theorem localScoreBound : LocalScoreBound := by
  intro p n Q F hq hf hi hm
  refine ⟨local_bound p Q F hq hf hi hm,fun hs he => ?_⟩
  by_cases h : p.l ≤ 2
  · exact .inl (small_equality hq hi hm hs h he)
  by_cases hd : 5 ≤ p.d
  · exact .inr ((large_local hq hf hi hm hs hd).2 he)
  have := p.small (by omega)
  have hd' : p.d = 4 := by omega
  have hl : p.l = 3 := by omega
  rcases (seven_local hd' hl hq hi hs).2 he with e|e
  · exact .inl ⟨by omega,hl.symm ▸ e⟩
  exact .inr ⟨by norm_num [EndpointParameters.P,hl,hd'],hl.symm ▸ e⟩

end FranklWangUniform
