module

public import FranklWangUniform.FiveWeights

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {p : EndpointParameters} {j : ℕ}

def diff (p : EndpointParameters) (j : ℕ) := wt p 5 j 2 - wt p 5 j 3

theorem diff_eq (hd : 6 ≤ p.d) (h₁ : p.l ≤ j) (h₂ : j < p.d) :
    diff p j = 2 * (D p 2 j * (1/2 - ((j : ℚ)-2)/((p.q : ℚ)-4))) := by
  have hl := (p.large hd).1
  have hq : p.q = p.d+p.l := rfl
  have h : 2*2 < p.q := by omega
  have a := wt_present h j 2
  rw [middle_portion (by omega) h₁ h₂] at a
  have b := wt_split h j 2
  have c : wt p (2*2) j 2 = D p 2 j := by
    rw [wt,Deletion.weight,ite_eq_left (by omega : 2 ≤ j),D]
  norm_num at a b c
  rw [c] at a b
  unfold diff
  linarith only [a,b]

theorem diff_le (hd : 6 ≤ p.d) (hj : j ∈ penaltyRanks p) :
    diff p j ≤ diff p p.l := by
  obtain ⟨hl,_,h⟩ := p.large hd
  obtain ⟨lo,hu⟩ := mem_Ico.mp hj
  rw [diff_eq hd (by omega) hu,diff_eq hd le_rfl p.l_lt_d]
  have hq : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have hl' : (4 : ℚ) ≤ p.l := by exact_mod_cast hl
  have hd' : (p.l : ℚ) < p.d := by exact_mod_cast p.l_lt_d
  have hp : (0 : ℚ) < p.q-2*2 := by linarith
  have h₁ : prob p 2 < 1/2 := by
    norm_num [prob]
    rw [div_lt_iff₀ (by linarith : (0 : ℚ) < p.q-4)]
    linarith
  have h₂ : ((p.q : ℚ)-2*2)*(1/2-prob p 2) ≤ ((p.l : ℚ)-2)/(2-1 : ℚ) := by
    have ht : (2 : ℚ)*p.d ≤ 3*p.l := by exact_mod_cast (by omega : 2*p.d ≤ 3*p.l)
    unfold prob
    push_cast
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    norm_num
    linarith
  have e := trace_gain hd (le_refl 2) (by omega) hj h₁ h₂
  norm_num [prob] at e
  exact mul_le_mul_of_nonneg_left e (by norm_num)

theorem diff_symm (hd : 6 ≤ p.d) (hj : j ∈ penaltyRanks p) :
    diff p (p.q-j) = -diff p j := by
  obtain ⟨lo,hu⟩ := mem_Ico.mp hj
  have hq : p.q = p.d+p.l := rfl
  have he : j ≤ p.q := by omega
  have hp : (0 : ℚ) < p.q.descFactorial 5 :=
    by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 5 ≤ p.q)
  apply mul_right_cancel₀ hp.ne'
  rw [diff,diff,neg_mul,sub_mul,sub_mul,
    wt_desc (a := 2) (b := 3) (Nat.sub_le _ _) (by omega),
    wt_desc (a := 3) (b := 2) (Nat.sub_le _ _) (by omega),
    wt_desc (a := 2) (b := 3) he (by omega),wt_desc (a := 3) (b := 2) he (by omega),
    Nat.sub_sub_self he]
  ring

theorem v_sandwich (hd : 6 ≤ p.d) :
    2*diff p p.l ≤ V p ∧ V p ≤ (19/7)*diff p p.l := by
  have hq : p.q = p.d+p.l := rfl
  have h (j) (hj : j ∈ penaltyRanks p) : -diff p p.l ≤ diff p j := by
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    have e := diff_le (j := p.q-j) hd (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [diff_symm hd hj] at e
    exact neg_le.mp e
  have hp (j) : 0 ≤ penalty p j := by unfold penalty; positivity
  have e := sum_le_sum (s := penaltyRanks p) fun j hj =>
    mul_le_mul_of_nonneg_left (diff_le hd hj) (hp j)
  have e' := sum_le_sum (s := penaltyRanks p) fun j hj =>
    mul_le_mul_of_nonneg_left (h j hj) (hp j)
  rw [← sum_mul,TailData.penalty_sum] at e e'
  have hv : V p = coeff p * diff p p.l - ∑ j ∈ penaltyRanks p, penalty p j * diff p j := by
    simp only [V,base,diff,mul_sub,sum_sub_distrib]
    ring
  rw [hv,coeff]
  have hg := (p.large hd).2.1
  have hj : p.l+1 ∈ penaltyRanks p := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hn : 0 ≤ diff p p.l := by linarith only [h _ hj,diff_le hd hj]
  constructor <;> linarith only [e,e',mul_le_mul_of_nonneg_right (rho_bound hd) hn]

theorem five_ratios (hd : 6 ≤ p.d) :
    0 < H p 3 ∧ H p 3 ≤ 2*H p 4 ∧ 5*H p 4 < 4*H p 3 ∧
    H p 3 < 2*V p ∧ V p < 2*H p 3 := by
  obtain ⟨hl,hg,hh⟩ := p.large hd
  have hq : p.q = p.d+p.l := rfl
  have hq' : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have hgap := p.lower_gap
  have hlow := p.lower_l
  have h : 2*2 < p.q := by omega
  have h₀ : (0 : ℚ) < p.d := by exact_mod_cast (by omega : 0 < p.d)
  have h₁ : (0 : ℚ) < p.q-4 := by
    have : (4 : ℚ) < p.q := by exact_mod_cast h
    linarith
  have h₂ : (0 : ℚ) < D p 2 p.l := by
    rw [D]
    exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : p.l-2 ≤ p.q-2*2))
      (by exact_mod_cast Nat.choose_pos (by omega : p.l ≤ p.q))
  let z := D p 2 p.l / ((p.q : ℚ)-4) / p.d
  have hz : 0 < z := by unfold z; positivity
  have ht : wt p (2*2) (p.l+1) 3 = D p 2 p.l * ((p.l+1 : ℚ)/p.d) := by
    rw [middle_wt (r := 2) (by omega),wt,Deletion.weight,ite_eq_left (by omega : 2 ≤ p.l),D]
  have a := wt_present h (p.l+1) 3
  have b := wt_split h (p.l+1) 3
  have e : portion p (2*2) (p.l+1) 3 = ((p.l : ℚ)-2)/((p.q : ℚ)-4) := by
    rw [portion,promotionCount,min_eq_right (by omega : p.l+1-3 ≤ p.q-2*2),
      Nat.cast_sub (by omega : 3 ≤ p.l+1),Nat.cast_sub h.le]
    push_cast
    ring
  rw [ht,e] at a
  rw [ht,a] at b
  have he₄ : H p 4 = z * ((p.l+1 : ℚ)*(p.l-2 : ℚ)) := by
    rw [H,a]
    unfold z
    ring
  have he₃ : H p 3 = z * ((p.l+1 : ℚ)*(p.d-2 : ℚ)) := by
    rw [H,eq_sub_of_add_eq b]
    unfold z
    field_simp
    rw [hq']
    ring
  have heD : diff p p.l = z * (p.d * ((p.d : ℚ)-p.l)) := by
    rw [diff_eq hd le_rfl p.l_lt_d]
    unfold z
    field_simp
    rw [hq']
    ring
  obtain ⟨hlo,hup⟩ := v_sandwich hd
  rw [heD] at hlo hup
  have lp : (0 : ℚ) < p.l+1 := by positivity
  have dp : (0 : ℚ) < p.d-2 := by
    have : (6 : ℚ) ≤ p.d := by exact_mod_cast hd
    linarith
  have v₁ : (p.d : ℚ)-2 ≤ 2*((p.l : ℚ)-2) := by
    have : (p.d : ℚ)+2 ≤ 2*p.l := by exact_mod_cast (by omega : p.d+2 ≤ 2*p.l)
    linarith
  have v₂ : 5*((p.l : ℚ)-2) < 4*((p.d : ℚ)-2) := by
    have : (5 : ℚ)*p.l < 4*p.d+2 := by exact_mod_cast (by omega : 5*p.l < 4*p.d+2)
    linarith
  have v₃ : ((p.l : ℚ)+1)*(p.d-2 : ℚ) < 4*(p.d*((p.d : ℚ)-p.l)) := by
    have : (5 : ℚ)*p.l < 4*p.d := by exact_mod_cast (by omega : 5*p.l < 4*p.d)
    nlinarith only [mul_lt_mul_of_pos_left this h₀,v₁]
  have v₄ : 19*(p.d*((p.d : ℚ)-p.l)) < 14*((p.l+1 : ℚ)*(p.d-2 : ℚ)) := by
    have r : (3 : ℚ)*p.d ≤ 4*(p.l+1 : ℚ) := by
      exact_mod_cast (by omega : 3*p.d ≤ 4*(p.l+1))
    nlinarith only [mul_le_mul_of_nonneg_right r dp.le,
      mul_le_mul_of_nonneg_left v₁ h₀.le,mul_pos h₀ dp]
  rw [he₃,he₄]
  refine ⟨mul_pos hz (mul_pos lp dp),?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v₁ lp.le) hz.le]
  · linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left v₂ lp) hz]
  · linarith only [hlo,mul_lt_mul_of_pos_left v₃ hz]
  · linarith only [hup,mul_lt_mul_of_pos_left v₄ hz]

end
end FranklWangUniform.Local
