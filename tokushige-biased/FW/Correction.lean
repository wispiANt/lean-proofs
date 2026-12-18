module

public import FW.Rank
public import FW.Fours

@[expose] public section

/-! The corrected rank bound at eleven, using the two alternatives for
the fourth layer separately. -/
namespace FW.Cells
open Finset
noncomputable section

theorem right_filter {n : ℕ} {F : Family n} (hr : Right F) (f : ℕ → Prop)
    [DecidablePred f] : Right (F.filter (fun X => f X.card)) := by
  intro X h i hi j hij hj
  obtain ⟨hx,hf⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hr _ hx _ hi _ hij hj,?_⟩
  rw [card_insert_of_notMem (fun h => hj (mem_erase.mp h).2),card_erase_add_one hi]
  exact hf

private theorem omitted_four {E : Family 11} (hr : Right E) (he : ∀ X ∈ E, X.card ≠ 4) :
    5*mass Q E ≤ 11*degree E (Fin.last 10) + val (cost 11 5 4) := by
  have hcost := cost_bound (show 0 < 11 by decide) 5 4 (by decide)
  have h := truncated_penalty (univ : PointSet 11) 5 4
  rw [card_univ,Fintype.card_fin] at h
  have ht := h.le.trans hcost
  let f := fun X : PointSet 11 => if (X ∩ univ).card < 4 then penalty univ 5 X else 0
  have hp : ∑ X ∈ E, f X ≤ val (cost 11 5 4) := by
    rw [sum_filter] at ht
    apply le_trans _ ht
    apply sum_le_sum_of_subset_of_nonneg (subset_univ E)
    intro X _ _
    unfold f
    split
    · exact mul_nonneg (wt_pos _ _).le (Nat.cast_nonneg _)
    exact le_rfl
  have hi := incidence univ hr
  rw [card_univ,Fintype.card_fin] at hi
  norm_num only [Nat.cast_ofNat] at hi
  apply le_trans _ (add_le_add hi hp)
  rw [mass_atom,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro X hx
  have h0 : 0 ≤ atom X := (wt_pos _ _).le
  have hn := he X hx
  simp only [f,inter_univ,penalty]
  split
  · next hl =>
    rw [Nat.cast_sub (show X.card ≤ 5 by omega),Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · next hl =>
    rw [add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 5 ≤ X.card by omega)) h0

private theorem extra_bound : val extra ≤ 30*wt 11 4 := by
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (val_nn q) q_bracket.1 4)
    (pow_le_pow_left₀ (val_nn p) critical_bracket.1 7)
    (pow_nonneg (val_nn _) _) (pow_nonneg Q_pos.le _)) (show (0:ℝ) ≤ 30 by norm_num)
  apply le_trans _ h'
  norm_num [extra,val,S,p,q]

theorem correction {F : Family 11} (hr : Right F) :
    3*mass Q F ≤ 11*degree F (Fin.last 10) + val (cost 11 3 3-extra) ∨
    5*mass Q F ≤ 11*degree F (Fin.last 10) + val (cost 11 5 4) := by
  let H := F.filter fun X => X.card = 4
  let E := F.filter fun X => ¬ X.card = 4
  have hh : Right H := right_filter hr (fun j => j = 4)
  have he : Right E := right_filter hr (fun j => ¬ j = 4)
  have h4 : ∀ X ∈ H, X.card = 4 := fun _ hx => (mem_filter.mp hx).2
  have hm : mass Q H + mass Q E = mass Q F := by
    simp only [mass_atom]
    exact sum_filter_add_sum_filter_not F (fun X => X.card = 4) atom
  have hd : degree H (Fin.last 10) + degree E (Fin.last 10) = degree F (Fin.last 10) := by
    simp only [degree,mass_atom,H,E,filter_filter]
    simpa only [filter_filter,and_comm] using sum_filter_add_sum_filter_not
      (F.filter fun X => Fin.last 10 ∈ X) (fun X => X.card = 4) atom
  have hmass (A : Family 11) (ha : A ⊆ H) : mass Q A = A.card * wt 11 4 := by
    rw [mass_atom]
    exact (sum_congr rfl (fun X hx => show atom X = wt 11 4 by rw [atom,h4 _ (ha hx)])).trans
      (by rw [sum_const,nsmul_eq_mul])
  by_cases hc : H.card ≤ 30
  · right
    have hi := small_four_layer H hh h4 hc
    have hf : 5*mass Q H ≤ 11*degree H (Fin.last 10) := by
      rw [degree,hmass H (Subset.refl _),hmass _ (filter_subset _ _),← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (wt_pos _ _).le
    linarith only [hm,hd,hf,omitted_four he (fun _ hx => (mem_filter.mp hx).2)]
  left
  have hi : 4*mass Q H ≤ 11*degree H (Fin.last 10) := by
    have h := incidence univ hh
    simp only [inter_univ,card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
    rw [mass_atom,mul_sum]
    exact le_trans (sum_le_sum fun X hx => by rw [h4 X hx,Nat.cast_ofNat,mul_comm]) h
  have hx : val extra ≤ mass Q H := by
    rw [hmass H (Subset.refl _)]
    exact extra_bound.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (le_of_not_ge hc : 30 ≤ H.card)) (wt_pos _ _).le)
  have h := shortfall univ 3 he
  rw [card_univ,Fintype.card_fin] at h
  have hc' := h.trans (add_le_add le_rfl (cost_bound (by decide : 0 < 11) 3 3 (by decide)))
  norm_num only [Nat.cast_ofNat] at hc'
  rw [val_sub (by decide +kernel : extra ≤ cost 11 3 3)]
  linarith only [hm,hd,hi,hx,hc']

theorem rank_sound {N : ℕ} {F : Family (N+1)} (hr : Right F) (hn : 5 ≤ N)
    {M a : ℝ} (ha : 0 ≤ a) (hm : M ≤ mass Q F) (he : degree F (Fin.last N) = a*M)
    {t : ℕ} (ht : 0 < t) (ht' : val t ≤ M)
    {k : ℕ} (hk : k ≤ min (N+1) 28) :
    val (rank (min (N+1) 28) t k) ≤ a := by
  have h := ordinary_rank hr (n := min (N+1) 28) (by omega)
    (min_le_left _ _) hk ha hm he ht ht'
  by_cases hN : N = 10
  · subst N
    change val (rank 11 t k) ≤ a
    rw [rank,ite_eq_left rfl]
    simp only [val,Nat.cast_max,Nat.cast_min,div_le_iff₀ S_pos,max_le_iff,min_le_iff]
    refine ⟨(div_le_iff₀ S_pos).mp h,?_⟩
    rcases correction hr with h1|h1
    · left
      apply (div_le_iff₀ S_pos).mp
      apply bound_le (by decide) ht ha ht'
      push_cast
      rw [← he]
      linarith only [hm,h1]
    · right
      apply (div_le_iff₀ S_pos).mp
      apply bound_le (by decide) ht ha ht'
      push_cast
      rw [← he]
      linarith only [hm,h1]
  simp only [rank,ite_eq_right (show min (N+1) 28 ≠ 11 by omega)]
  exact h

theorem marginal {N : ℕ} {F : Family (N+1)} (hr : Right F) (hn : 5 ≤ N)
    {M a : ℝ} (ha : 0 ≤ a) (hu : a ≤ Q) (hm : M ≤ mass Q F)
    (he : degree F (Fin.last N) = a*M) (hv : (present F).Nonempty)
    (hf : Downward F) {b : Exp} (hb : 0 < b.real) (hM : 0 ≤ M) :
    Marginal (min (N+1) 28) b ((M/P^2)^b.real) a := by
  have hpos := P_pos
  have e : P^2*((M/P^2)^b.real)^b.real⁻¹ = M := by
    rw [Real.rpow_rpow_inv (by positivity) hb.ne',mul_div_cancel₀ _ (by positivity)]
  refine ⟨ha,hu,?_,?_⟩
  · rw [e]
    exact fun t k ht hk ht' => rank_sound hr hn ha hm he ht ht' hk
  rw [e,← he,last_degree]
  by_cases h : N+1 < 28
  · rw [min_eq_left h.le]
    apply le_trans (hit_bound (Nat.succ_pos _) h.ne)
    change Q*P^N ≤ _
    apply mul_le_mul_of_nonneg_left _ Q_pos.le
    obtain ⟨Y,hy⟩ := hv
    have hsub : ({∅} : Family N) ⊆ present F :=
      singleton_subset_iff.mpr (hf.present _ hy _ (empty_subset _))
    simpa [mass,Q_add] using mass_mono Q_pos Q_lt_one hsub
  rw [min_eq_right (le_of_not_gt h), hit,ite_eq_left rfl,show val 0 = 0 by simp [val]]
  exact mul_nonneg Q_pos.le (mass_nonneg Q_pos.le Q_lt_one.le _)

end
end FW.Cells
