module

public import FranklWangUniform.FiveScore

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {p : EndpointParameters} {Q : Finset (Fin n)} {F : Family n}

def TriangleModel (Q : Finset (Fin n)) (F : Family n) :=
  ∃ W, W.card = 3 ∧ InitialIn W Q ∧ ∀ A ⊆ Q, A ∈ F ↔ 2 ≤ (A ∩ W).card

theorem five_graph (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hs : ShiftedIn Q F)
    (hne : F.Nonempty) (hn : num F 1 = 0) (hd : 6 ≤ p.d) :
    score p 5 F ≤ triangleValue p ∧ (triangleValue p ≤ score p 5 F → TriangleModel Q F) := by
  have h4 := card_le_card (level_sub hf 4)
  have h5 := card_le_card (level_sub ((robust_sub _).trans hf) 5)
  rw [card_powersetCard,hq] at h4 h5
  have he : num F 2 ≤ 4 := graph_bound (level_sub hf _) hi (by omega)
    |>.trans (by omega)
  have ht := triangle_count hf hi
  have hb := four_bound hq hf (vertices_sub (level_sub hf 2))
    (fun _ ha => vertices_sub (all_edges hf hi ha))
  have e₃ : (num F 2 : ℚ) + num F 3 ≤ 10 := by exact_mod_cast pair_triple hq hf hi
  have e₄ : (num F 4 : ℚ) ≤ 5 := by exact_mod_cast (show num F 4 ≤ 5 from h4)
  have e₅ : (num (robust F) 5 : ℚ) ≤ 1 := by exact_mod_cast (show num (robust F) 5 ≤ 1 from h5)
  have eb : (num (robust F) 4 : ℚ) + (vertices F).card ≤ 5 := by exact_mod_cast hb
  obtain ⟨a,b,c,d,e⟩ := five_ratios hd
  have hp : 0 ≤ H p 4 := wt_nonneg _ _ _ _
  have hp' : 0 ≤ H p 5 := wt_nonneg _ _ _ _
  have le : score p 5 F ≤ triangleValue p + ((num F 2 : ℚ)-3)*V p +
      ((num (robust F) 3 : ℚ)-1)*H p 3 + (3-((vertices F).card : ℚ))*H p 4 := by
    rw [five_expansion hq hf hi hm hne hn,triangleValue,V]
    linarith only [mul_le_mul_of_nonneg_right e₃ (base_pos hd (.inl rfl)).le,
      mul_le_mul_of_nonneg_right e₄ (base_pos hd (.inr rfl)).le,
      mul_le_mul_of_nonneg_right e₅ hp',mul_le_mul_of_nonneg_right eb hp]
  by_cases h : 0 < num (robust F) 3
  · obtain ⟨Y,hy⟩ := card_pos.mp h
    have cy := (level_mem.mp hy).2
    have eq : num F 2 = 3 := by rw [num,triangle_edges hf hi hy,card_powersetCard,cy]; decide
    rw [eq,triangle_vertices hf hi hy,cy,show num (robust F) 3 = 1 by omega] at le
    exact ⟨by norm_num at le; exact le,fun _ => ⟨Y,cy,triangle_model hf hi hm hs hy⟩⟩
  have z : num (robust F) 3 = 0 := by omega
  rw [z,Nat.cast_zero] at le
  suffices score p 5 F < triangleValue p from ⟨this.le,fun h => (this.not_ge h).elim⟩
  by_cases he' : num F 2 = 0
  · rw [he',Nat.cast_zero] at le
    linarith only [le,a,c,d,mul_nonneg (Nat.cast_nonneg (α := ℚ) (vertices F).card) hp]
  have hv := vertices_bound hf hi hm (by omega) z
  have ev : (num F 2 : ℚ)+1 ≤ (vertices F).card := by exact_mod_cast hv
  have aux := mul_le_mul_of_nonneg_right ev hp
  interval_cases num F 2 <;> norm_num at le aux <;> linarith only [le,aux,a,b,c,d,e]

theorem five_small (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F)
    (hne : F.Nonempty) (hn : num F 1 = 0) (hd : p.d = 5) :
    score p 5 F < 2*p.l/(p.q : ℚ) := by
  have hl : p.l = 3 := by have := p.small hd.le; omega
  have hp : p.q = 8 := by unfold EndpointParameters.q; omega
  have e₃ : (num F 2 : ℚ) + num F 3 ≤ 10 := by exact_mod_cast pair_triple hq hf hi
  have he : (num F 2 : ℚ) ≤ 4 := by
    exact_mod_cast (graph_bound (level_sub hf _) hi (by omega)).trans (by omega : Q.card-1 ≤ 4)
  have ht : (num (robust F) 3 : ℚ) ≤ 1 := by exact_mod_cast triangle_count hf hi
  have h4 := card_le_card (level_sub ((robust_sub _).trans hf) 4)
  rw [card_powersetCard,hq] at h4
  have e₄ : (num (robust F) 4 : ℚ) ≤ 5 := by exact_mod_cast (show num (robust F) 4 ≤ 5 from h4)
  rw [five_expansion hq hf hi hm hne hn]
  have eq : penaltyRanks p = {4} := by rw [penaltyRanks,hl,hd]; decide
  norm_num [base,H,eq,coeff,wt,Deletion.weight,penalty,hl,hd,hp,Nat.choose]
  linarith only [e₃,he,ht,e₄,Nat.cast_nonneg (α := ℚ) (num F 4)]

theorem five_bound (hq : Q.card = 5) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hs : ShiftedIn Q F)
    (hd : 5 ≤ p.d) :
    score p 5 F ≤ 2*p.l/(p.q : ℚ) ∧
      (score p 5 F = 2*p.l/(p.q : ℚ) → p.P = 0 ∧ TriangleModel Q F) := by
  have hgap : p.l+1 < p.d := by
    by_cases h : p.d = 5
    · have := p.small h.le; omega
    have := (p.large (by omega)).2.1
    omega
  by_cases hn : F.Nonempty ∧ num F 1 = 0 ∧ 6 ≤ p.d
  · obtain ⟨a,b,c⟩ := hn
    obtain ⟨le,h⟩ := five_graph hq hf hi hm hs a b c
    obtain ⟨le',h'⟩ := triangle_bound (p := p) (by have := p.large c; omega)
    exact ⟨le.trans le',fun he => ⟨h' (le'.antisymm (he.ge.trans le)),h (le'.trans he.ge)⟩⟩
  suffices score p 5 F < 2*p.l/(p.q : ℚ) from ⟨this.le,fun h => (this.ne h).elim⟩
  by_cases h : F.Nonempty
  · by_cases e : num F 1 = 0
    · exact five_small hq hf hi hm h e (by by_contra he; exact hn ⟨h,e,by omega⟩)
    exact singleton_score hq hf hi hm hgap (by omega)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp only [score,mass,robust,filter_empty,sum_empty,mul_zero,add_zero,sum_const_zero,sub_zero]
  have := p.one_le_l
  unfold EndpointParameters.q
  positivity

end
end FranklWangUniform.Local
