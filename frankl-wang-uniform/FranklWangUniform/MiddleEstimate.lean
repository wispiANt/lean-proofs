module

public import FranklWangUniform.MiddleRank
public import FranklWangUniform.Deletion

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section

namespace EndpointParameters

theorem large (p : EndpointParameters) (hd : 6 ≤ p.d) :
    4 ≤ p.l ∧ 2 ≤ p.d-p.l ∧ 2*(p.d-p.l) ≤ p.l := by
  have hl := p.lower_l
  have hg := p.lower_gap
  by_cases h : 7 ≤ p.l
  · omega
  interval_cases p.l <;> omega

theorem small (p : EndpointParameters) (hd : p.d ≤ 5) :
    (p.d = 2 ∧ p.l = 1) ∨ (p.d = 3 ∧ p.l = 2) ∨ (p.d = 4 ∧ (p.l = 2 ∨ p.l = 3)) ∨
      (p.d = 5 ∧ p.l = 3) := by
  have := p.two_le_d
  have := p.one_le_l
  have := p.l_lt_d
  have := p.d_le_two_l
  have := p.lower_l
  have := p.lower_gap
  omega

end EndpointParameters

namespace Local
variable {p : EndpointParameters} {r : ℕ}

def D (p : EndpointParameters) (r j : ℕ) : ℚ :=
  (↑((p.q-2*r).choose (j-r)) : ℚ) / p.q.choose j

def prob (p : EndpointParameters) (r : ℕ) : ℚ :=
  ((p.l : ℚ)-r) / ((p.q : ℚ)-2*r)

def u (p : EndpointParameters) (r : ℕ) : ℚ :=
  min (1/2) (r / ((r : ℚ)-1) * prob p r)

theorem middle_prob (hr : 2 ≤ r) (hl : r < p.l) :
    0 < prob p r ∧ prob p r < u p r ∧ u p r ≤ 1/2 ∧
    ((p.q : ℚ)-2*r)*(u p r-prob p r) ≤ ((p.l : ℚ)-r)/(r-1 : ℚ) := by
  have hd : (p.l : ℚ) < p.d := by exact_mod_cast p.l_lt_d
  have hq : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hl' : (r : ℚ) < p.l := by exact_mod_cast hl
  have h₁ : (0 : ℚ) < p.q-2*(r : ℚ) := by linarith
  have h₂ : (0 : ℚ) < (r : ℚ)-1 := by linarith
  have h₃ : 0 < prob p r := div_pos (by linarith) h₁
  have hp : prob p r < 1/2 := by rw [prob,div_lt_iff₀ h₁]; linarith
  have h₄ : (1 : ℚ) < r / ((r : ℚ)-1) := by rw [lt_div_iff₀ h₂]; linarith
  refine ⟨h₃,lt_min hp (lt_mul_of_one_lt_left h₃ h₄),min_le_left _ _,?_⟩
  refine (mul_le_mul_of_nonneg_left (sub_le_sub
    (min_le_right (1/2 : ℚ) (r / ((r : ℚ)-1) * prob p r)) (le_refl (prob p r))) h₁.le).trans_eq ?_
  unfold prob
  field_simp
  ring

/-- Uniform bound on the ratio correction, including the r=2
comparison of the five-coordinate graph weights. -/
theorem ratio_step {b : ℕ} {T : ℚ} (hd : 6 ≤ p.d) (hr : 2 ≤ r) (hl : r < p.l)
    (hb : p.l ≤ b) (hb' : b+1 ≤ p.d-1) (hT : 0 < T)
    (hT' : T ≤ ((p.l : ℚ)-r)/(r-1 : ℚ)) :
    D p r (b+1) ≤ D p r b * (1+1/T) := by
  have hq : p.q = p.d+p.l := rfl
  have hq' : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have ht := (p.large hd).2.2
  have hd' : (2 : ℚ)*p.d ≤ 3*p.l := by exact_mod_cast (by omega : 2*p.d ≤ 3*p.l)
  have hbl : (p.l : ℚ) ≤ b := by exact_mod_cast hb
  have hbd : (b : ℚ)+1 < p.d := by exact_mod_cast (by omega : b+1 < p.d)
  have hrl : (r : ℚ) < p.l := by exact_mod_cast hl
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hx : (0 : ℚ) < r-1 := by linarith
  have hy : (0 : ℚ) < b+1-(r : ℚ) := by linarith
  have hz : (0 : ℚ) < p.q-(b : ℚ) := by linarith
  unfold D
  rw [trace_density_step (by omega : r ≤ b) (by omega : b+1+r ≤ p.q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (mul_pos hy hz) hT,one_mul]
  by_cases h : (p.q : ℚ)-2*b-1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      hT.le).trans (mul_pos hy hz).le
  have h₁ : T * (r : ℚ) ≤ 2*(p.l-(r : ℚ)) := by
    have e := (le_div_iff₀ hx).mp hT'
    nlinarith
  have h₂ : 2*((p.q : ℚ)-2*b-1) ≤ p.q-(b : ℚ) := by linarith
  have he := mul_le_mul h₁ h₂ (by linarith) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right (show (p.l : ℚ)-r ≤ b+1-(r : ℚ) by linarith) hz.le
  linarith only [he,h₃]

theorem trace_gain {j : ℕ} {z : ℚ} (hd : 6 ≤ p.d) (hr : 2 ≤ r) (hl : r < p.l)
    (hj : j ∈ penaltyRanks p) (hz : prob p r < z)
    (hT : ((p.q : ℚ)-2*r)*(z-prob p r) ≤ ((p.l : ℚ)-r)/(r-1 : ℚ)) :
    D p r j * (z - ((j : ℚ)-r)/((p.q : ℚ)-2*r)) ≤ D p r p.l * (z-prob p r) := by
  let B : ℚ := p.q-2*(r : ℚ)
  let T := B*(z-prob p r)
  have hq : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have h₁ : (r : ℚ) < p.l := by exact_mod_cast hl
  have h₂ : (p.l : ℚ) < p.d := by exact_mod_cast p.l_lt_d
  have hb : 0 < B := by unfold B; linarith
  have ht : 0 < T := mul_pos hb (sub_pos.mpr hz)
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have step (b : ℕ) (h : b < j-p.l) :
      D p r (p.l+(b+1)) ≤ D p r (p.l+b) * (1+1/T) :=
    ratio_step (b := p.l+b) hd hr hl (by omega) (by omega) ht hT
  have e := middle_product_le (fun b => D p r (p.l+b)) B T (j-p.l) hb ht.le
    (fun _ _ => by unfold D; positivity) step
  have h₃ : (T - (↑(j-p.l : ℕ) : ℚ))/B = z - ((j : ℚ)-r)/B := by
    rw [Nat.cast_sub (by omega : p.l ≤ j)]
    change (B*(z-((p.l : ℚ)-r)/B) - _) / B = _
    field_simp
    ring
  have h₄ : T/B = z-prob p r := mul_div_cancel_left₀ _ hb.ne'
  rwa [Nat.add_sub_of_le (by omega : p.l ≤ j),Nat.add_zero,h₃,h₄] at e

theorem bonus_margin (hd : 6 ≤ p.d) (hr : 3 ≤ r) (hl : r < p.l) :
    2*(u p r - prob p r) >
      (r : ℚ)/2 * (prob p r - ((r : ℚ)-1)*u p r/r) * ((p.l+1 : ℚ)/p.d) := by
  obtain ⟨hp,hpu,_,_⟩ := middle_prob (by omega : 2 ≤ r) hl
  have hq : (p.q : ℚ) = p.d+p.l := by simp [EndpointParameters.q]
  have h₁ : (r : ℚ) < p.l := by exact_mod_cast hl
  have h₂ : (p.l : ℚ) < p.d := by exact_mod_cast p.l_lt_d
  have h₃ : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have h₄ : (0 : ℚ) < p.d := by linarith
  have hb : 0 < (p.q : ℚ)-2*r := by linarith
  have hr' : (0 : ℚ) < r := by linarith
  have hr'' : (0 : ℚ) < (r : ℚ)-1 := by linarith
  have hP : -2*(p.d : ℚ)^2+p.d*(p.l : ℚ)+2*(p.l : ℚ)^2+3*p.d-3*p.l-1 ≤ 0 := by
    exact_mod_cast p.comparison
  rcases min_choice (1/2 : ℚ) (r/((r : ℚ)-1)*prob p r) with h|h
  · change u p r = _ at h
    rw [h,prob]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*((p.q : ℚ)-2*r)*p.d by positivity)
    field_simp
    rw [hq]
    have he := mul_nonneg (show (0 : ℚ) ≤ p.l+1 by positivity)
      (mul_nonneg (sub_nonneg.mpr h₃) (show (0 : ℚ) ≤ p.d-(p.l : ℚ)+2 by linarith))
    nlinarith [he]
  · have e : ((r : ℚ)-1)*u p r/r = prob p r := by
      unfold u
      rw [h]
      field_simp
    rw [e,sub_self,mul_zero,zero_mul]
    exact mul_pos (by norm_num) (sub_pos.mpr hpu)

end Local
end
end FranklWangUniform
