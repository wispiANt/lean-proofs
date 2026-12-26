module

public import FranklWangUniform.FiveDifference

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {p : EndpointParameters} {j : ℕ}

def ordinary (p : EndpointParameters) (m i : ℕ) :=
  coeff p * wt p m p.l i - ∑ j ∈ penaltyRanks p, penalty p j * wt p m j i

theorem ordinary_split {m : ℕ} (hm : m < p.q) (i : ℕ) :
    ordinary p (m+1) i + ordinary p (m+1) (i+1) = ordinary p m i := by
  unfold ordinary
  simp_rw [← wt_split hm _ i,mul_add,sum_add_distrib]
  ring

def triangleValue (p : EndpointParameters) :=
  3*base p 2 + 7*base p 3 + 5*base p 4 + base p 5 + H p 3 + 2*H p 4 + H p 5

def tri (p : EndpointParameters) (j : ℕ) := 3*wt p 3 j 2 + wt p 3 j 3

theorem triangle_expand (hq : 5 ≤ p.q) :
    triangleValue p = coeff p * tri p p.l + wt p 3 (p.l+1) 3 -
      ∑ j ∈ penaltyRanks p, penalty p j * tri p j := by
  have a : triangleValue p = 3*ordinary p 3 2 + ordinary p 3 3 + wt p 3 (p.l+1) 3 := by
    unfold triangleValue H
    change 3*ordinary p 5 2 + 7*ordinary p 5 3 + 5*ordinary p 5 4 + ordinary p 5 5 + _ + _ + _ = _
    simp only [← ordinary_split (by omega : 3 < p.q),← ordinary_split (by omega : 4 < p.q),
      ← wt_split (by omega : 3 < p.q),← wt_split (by omega : 4 < p.q)]
    norm_num
    ring
  rw [a]
  simp only [ordinary,tri,mul_add,mul_left_comm (penalty p _) (3 : ℚ),sum_add_distrib,← mul_sum]
  ring

theorem tri_formula (hj : 3 ≤ j) (hj' : j ≤ p.q) :
    tri p j * (p.q.descFactorial 3 : ℚ) =
      j*((j : ℚ)-1)*(3*(p.q : ℚ)-2*j-2) := by
  rw [tri,add_mul,mul_assoc,wt_desc (a := 2) (b := 1) hj' (by omega),
    wt_desc (a := 3) (b := 0) hj' (by omega)]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero,Nat.cast_mul,
    Nat.cast_sub hj',Nat.cast_sub (by omega : 2 ≤ j),Nat.cast_sub (by omega : 1 ≤ j)]
  push_cast
  ring

theorem triangle_penalty (hl : 3 ≤ p.l) :
    (∑ j ∈ penaltyRanks p, penalty p j * tri p j) * (p.q.descFactorial 3 : ℚ) =
      ((p.d : ℚ)-1) * (2*(p.q-1 : ℚ)*(p.d-p.l-1 : ℚ)) := by
  let f (j : ℕ) := ((j : ℚ)-p.l-1)*(3*(p.q : ℚ)-p.l-2-j)
  have hq : p.q = p.d+p.l := rfl
  have hd := p.l_lt_d
  rw [sum_mul]
  calc
    _ = ((p.d : ℚ)-1) * ∑ j ∈ Ico (p.l+1) p.d, (f (j+1)-f j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨lo,hu⟩ := mem_Ico.mp hj
      have hj' : (1 : ℚ) < j := by exact_mod_cast (by omega : 1 < j)
      have hz : (0 : ℚ) < j-1 := by linarith
      have hj'' : (0 : ℚ) < j := by linarith
      rw [mul_assoc,tri_formula (by omega) (by omega),penalty,
        Nat.cast_sub (by omega : 1 ≤ p.d),Nat.cast_sub (by omega : 1 ≤ j)]
      unfold f
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [sum_Ico_eq_sub _ hd,sum_range_sub,sum_range_sub]
      simp only [f,hq,Nat.cast_add,Nat.cast_succ]
      ring

theorem triangle_gap (hl : 3 ≤ p.l) :
    (2 * p.l / (p.q : ℚ) - triangleValue p) * (p.q.descFactorial 3 : ℚ) =
      -(p.d : ℚ) * p.P := by
  have hd := p.l_lt_d
  have hq : p.q = p.d+p.l := rfl
  have h₁ : (0 : ℚ) < p.q := by exact_mod_cast (by omega : 0 < p.q)
  have h₂ : (0 : ℚ) < p.l := by exact_mod_cast (by omega : 0 < p.l)
  rw [triangle_expand (by omega),sub_mul,sub_mul,add_mul,mul_assoc (coeff p),
    tri_formula hl (by omega),triangle_penalty hl,
    wt_desc (a := 3) (b := 0) (by omega : p.l+1 ≤ p.q) (by omega)]
  simp only [coeff,EndpointParameters.P,Nat.descFactorial_succ,Nat.descFactorial_zero,
    Nat.sub_zero,mul_one,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p.d),
    Nat.cast_sub (by omega : 1 ≤ p.q),Nat.cast_sub (by omega : 2 ≤ p.q),
    Nat.cast_sub (by omega : 2 ≤ p.l+1),Nat.add_sub_cancel]
  push_cast
  field_simp
  rw [hq]
  push_cast
  ring

theorem triangle_bound (hl : 3 ≤ p.l) :
    triangleValue p ≤ 2 * p.l / (p.q : ℚ) ∧
      (triangleValue p = 2 * p.l / (p.q : ℚ) → p.P = 0) := by
  have hq : p.q = p.d+p.l := rfl
  have h : (0 : ℚ) < p.q.descFactorial 3 :=
    by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ p.q)
  have hp : (p.P : ℚ) ≤ 0 := by exact_mod_cast (show p.P ≤ 0 from p.comparison)
  have hd : (0 : ℚ) < p.d := by exact_mod_cast (by have := p.two_le_d; omega : 0 < p.d)
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ h
    rw [triangle_gap hl]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le) hp
  intro he
  have e := triangle_gap hl
  rw [he,sub_self,zero_mul] at e
  exact_mod_cast (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr hd.ne')

theorem singleton_gap (hd : p.l+1 < p.d) :
    ordinary p 1 1 < 2 * p.l / (p.q : ℚ) := by
  have hq : p.q = p.d+p.l := rfl
  have hl := p.one_le_l
  have h₁ : (0 : ℚ) < p.q := by exact_mod_cast (by omega : 0 < p.q)
  have h (j) (hj : j ≤ p.q) : wt p 1 j 1 * (p.q : ℚ) = j := by
    simpa [Nat.descFactorial_succ] using wt_desc (a := 1) (b := 0) hj (by omega)
  have e : (∑ j ∈ penaltyRanks p, penalty p j * p.l) <
      ∑ j ∈ penaltyRanks p, penalty p j * wt p 1 j 1 * (p.q : ℚ) := by
    apply sum_lt_sum_of_nonempty (show (penaltyRanks p).Nonempty from
      ⟨p.l+1,mem_Ico.mpr ⟨le_rfl,hd⟩⟩)
    intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    rw [mul_assoc,h _ (by omega)]
    have : 0 < j-1 := by omega
    have : 0 < p.d-1 := by omega
    have : 0 < j := by omega
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (show p.l < j by omega))
      (by unfold penalty; positivity)
  rw [← sum_mul,TailData.penalty_sum,← sum_mul] at e
  rw [lt_div_iff₀ h₁,ordinary,sub_mul,mul_assoc,h _ (by omega),coeff]
  linarith only [e]

end
end FranklWangUniform.Local
