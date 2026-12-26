module

public import FranklWangUniform.GraphCounts

@[expose] public section

namespace FranklWangUniform.Local
open Finset DrawSpace
noncomputable section
variable {n i : ℕ} {p : EndpointParameters} {Q Y A : Finset (Fin n)} {F : Family n}

theorem score_sum (p : EndpointParameters) (m : ℕ) (F : Family n) :
    score p m F = (∑ A ∈ F, ordinary p m A.card) + mass p m (p.l+1) (robust F) := by
  simp only [score,ordinary,mass,sum_sub_distrib,mul_sum]
  rw [sum_comm (s := penaltyRanks p)]
  ring

theorem rank_sum (hf : F ⊆ Q.powerset) (f : ℕ → ℚ) :
    (∑ A ∈ F, f A.card) = ∑ i ∈ range (Q.card+1), (num F i : ℚ)*f i := by
  have h : ∀ A ∈ F, A.card ∈ range (Q.card+1) := fun A ha =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (hf ha))))
  rw [← sum_fiberwise_of_maps_to' h]
  simp [num,level]

theorem singleton_score (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hd : p.l+1 < p.d)
    (h : 0 < num F 1) : score p 5 F < 2*p.l/(p.q : ℚ) := by
  obtain ⟨A,hA⟩ := card_pos.mp h
  obtain ⟨ha,hc⟩ := level_mem.mp hA
  obtain ⟨x,rfl⟩ := card_eq_one.mp hc
  have hx := mem_powerset.mp (hf ha) (mem_singleton_self x)
  have hit (B) (hb : B ∈ F) : x ∈ B := by
    obtain ⟨w,hw⟩ := card_pos.mp (hi _ ha _ hb)
    exact (mem_singleton.mp (mem_inter.mp hw).1) ▸ (mem_inter.mp hw).2
  have hr : robust F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨hb,hd⟩ := robust_mem.mp hb
    exact notMem_erase x B (hit _ (hd x (hit B hb)))
  have e : (∑ A ∈ F, ordinary p 5 A.card) =
      ∑ B ∈ (Q.erase x).powerset, ordinary p 5 (B.card+1) := by
    refine sum_bij' (fun A _ => A.erase x) (fun B _ => insert x B) ?_ ?_ ?_ ?_ ?_
    · exact fun A ha => mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (hf ha)))
    · intro B hb
      exact hm _ ha _ (insert_subset hx ((mem_powerset.mp hb).trans (erase_subset _ _)))
        (singleton_subset_iff.mpr (mem_insert_self _ _))
    · exact fun A ha => insert_erase (hit _ ha)
    · exact fun B hb => erase_insert (fun h => notMem_erase _ _ (mem_powerset.mp hb h))
    intro A ha
    rw [card_erase_add_one (hit _ ha)]
  have hq' : p.q = p.d + p.l := rfl
  have hl := p.one_le_l
  have := p.d_le_two_l
  have hq₁ : 4 < p.q := by omega
  rw [score_sum,hr,mass,sum_empty,add_zero,e,
    rank_sum (Q := Q.erase x) (Subset.refl _) (fun a => ordinary p 5 (a+1))]
  have num' (i) : num (Q.erase x).powerset i = Nat.choose 4 i := by
    have e : level (Q.erase x).powerset i = (Q.erase x).powersetCard i := by
      ext; simp [level]
    rw [num,e,card_powersetCard,card_erase_of_mem hx,hq]
  rw [card_erase_of_mem hx,hq]
  apply lt_of_eq_of_lt _ (singleton_gap hd)
  norm_num [sum_range_succ,num',Nat.choose,← ordinary_split (by omega : 1 < p.q),
    ← ordinary_split (by omega : 2 < p.q),← ordinary_split (by omega : 3 < p.q),
    ← ordinary_split hq₁]
  ring

theorem five_expansion (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hne : F.Nonempty)
    (hn : num F 1 = 0) (p : EndpointParameters) :
    score p 5 F = num F 2 * base p 2 + num F 3 * base p 3 + num F 4 * base p 4 + base p 5 +
      num (robust F) 3 * H p 3 + num (robust F) 4 * H p 4 + num (robust F) 5 * H p 5 := by
  have low (A) (ha : A ∈ F) : 2 ≤ A.card := by
    have h := hi _ ha _ ha
    rw [inter_self] at h
    by_contra! he
    exact (card_pos.mpr (show (level F 1).Nonempty from ⟨A,level_mem.mpr ⟨ha,by omega⟩⟩)).ne' hn
  have hz : num F 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨ha,hc⟩ := level_mem.mp ha
    have := low _ ha
    omega
  have hr (i : ℕ) (h : i ≤ 2) : num (robust F) i = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨ha,hc⟩ := level_mem.mp ha
    obtain ⟨ha,hd⟩ := robust_mem.mp ha
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by have := low _ ha; omega)
    have e := low _ (hd x hx)
    rw [card_erase_of_mem hx] at e
    omega
  have h5 : num F 5 = 1 := by
    obtain ⟨A,ha⟩ := hne
    have h := card_le_card (level_sub hf 5)
    rw [card_powersetCard,hq,Nat.choose_self] at h
    exact le_antisymm h (card_pos.mpr ⟨Q,level_mem.mpr
      ⟨hm _ ha Q Subset.rfl (mem_powerset.mp (hf ha)),hq⟩⟩)
  rw [score_sum,mass,rank_sum hf,rank_sum ((robust_sub _).trans hf),hq]
  simp only [sum_range_succ,sum_range_zero,hz,hn,hr 0 (by decide),hr 1 (by decide),
    hr 2 (by decide),h5,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add,ordinary,base,H]
  ring

end
end FranklWangUniform.Local
