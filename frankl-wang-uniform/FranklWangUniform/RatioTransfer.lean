module

public import FranklWangUniform.RatioMonotonicity
public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform
open Finset

theorem falling_nat (a j : ℕ) : falling a j = (a.descFactorial j : ℚ) := by
  by_cases h : j ≤ a
  · rw [falling,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    exact (Nat.cast_sub ((mem_range.mp hi).le.trans h)).symm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero]
    exact prod_eq_zero (mem_range.mpr (by omega : a < j)) (sub_self _)

theorem falling_pos {a : ℚ} {j : ℕ} (h : (j : ℚ) ≤ a) : 0 < falling a j := by
  apply prod_pos
  intro i hi
  exact sub_pos.mpr ((show (i : ℚ) < j by exact_mod_cast mem_range.mp hi).trans_le h)

theorem falling_succ (a : ℚ) (j : ℕ) : falling a (j+1) = falling a j * (a-j) :=
  prod_range_succ _ _

/-- Monotonicity holds term by term in the falling-product sum for the model ratio. For b < i the last two
denominator factors are unpaired. For b = i use the two-factor inequality. -/
theorem term_antitone {x y l : ℚ} (hl : l ≤ x) (hxy : x ≤ y)
    {i b : ℕ} (hi : (i : ℚ)+1 ≤ l) (hb : b ≤ i) :
    falling y b / falling (y+l-1) (2*i) ≤ falling x b / falling (x+l-1) (2*i) := by
  induction i generalizing b with
  | zero =>
    obtain rfl : b = 0 := by omega
    simp [falling]
  | succ i ih =>
    rw [Nat.cast_succ] at hi
    have h0 : (i : ℚ)+1 ≤ l := by linarith
    have p : 0 < x+l-1-2*i := by linarith
    have q : 0 < x+l-1-(2*i+1) := by linarith
    have den (z : ℚ) : falling (z+l-1) (2*(i+1)) =
        falling (z+l-1) (2*i) * ((z+l-1-2*i)*(z+l-1-(2*i+1))) := by
      rw [show 2*(i+1) = 2*i+1+1 by omega,falling_succ,falling_succ _ (2*i)]
      push_cast
      ring
    rw [den,den]
    by_cases h : b ≤ i
    · rw [← div_div (falling y b),← div_div (falling x b)]
      have hb' : (b : ℚ) ≤ i := by exact_mod_cast h
      refine div_le_div₀ ?_ (ih h0 h) (mul_pos p q) ?_
      · exact (div_pos (falling_pos (by linarith)) (falling_pos (by push_cast; linarith))).le
      · exact mul_le_mul (by linarith) (by linarith) q.le (by linarith)
    · obtain rfl : b = i+1 := by omega
      rw [falling_succ y,falling_succ x,← div_mul_div_comm,← div_mul_div_comm]
      have e (z : ℚ) : z+l-1-2*i = (z-i)+(l-1-i) := by ring
      have f (z : ℚ) : z+l-1-(2*i+1) = (z-i)+(l-2-i) := by ring
      rw [e,e x,f,f x]
      refine mul_le_mul (ih h0 le_rfl) (ratio_factor_antitone (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_
      · exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      · exact (div_pos (falling_pos (by linarith)) (falling_pos (by push_cast; linarith))).le

theorem certificate_index {p : EndpointParameters} {t i : ℕ}
    (ht : t = 2 ∨ t = 3) (hi : 1 ≤ i)
    (hb : i*(p.d-p.l+t-1) ≤ (t-1)*p.l) :
    ∃ L ≤ p.l, (t,i,L) ∈ certificateRows := by
  have h := p.lower_gap
  rcases ht with rfl|rfl
  · have hu : i < 4 := by
      by_contra! hh
      have := (Nat.mul_le_mul_right (p.d-p.l+2-1) hh).trans hb
      omega
    interval_cases i
    · exact ⟨2,by omega,by decide⟩
    · exact ⟨6,by omega,by decide⟩
    · exact ⟨22,by omega,by decide⟩
  · have hu : i < 8 := by
      by_contra! hh
      have := (Nat.mul_le_mul_right (p.d-p.l+3-1) hh).trans hb
      omega
    interval_cases i
    · exact ⟨2,by omega,by decide⟩
    · exact ⟨3,by omega,by decide⟩
    · exact ⟨6,by omega,by decide⟩
    · exact ⟨10,by omega,by decide⟩
    · exact ⟨18,by omega,by decide⟩
    · exact ⟨41,by omega,by decide⟩
    · exact ⟨378,by omega,by decide⟩

def modelRatio (t i l d : ℕ) : ℚ :=
  (∑ b ∈ range (i+1), ((t+2*i).choose b : ℚ) * falling (l-1 : ℚ) (2*i-b) *
    falling d b) / falling (d+l-1 : ℚ) (2*i)

theorem modelRatio_bound {p : EndpointParameters} {t i : ℕ}
    (ht : t = 2 ∨ t = 3) (hi : i < p.l)
    (hb : i*(p.d-p.l+t-1) ≤ (t-1)*p.l) :
    modelRatio t i p.l p.d ≤ 1 + (if t = 2 then 1/4 else 9/10 : ℚ)*p.l/(p.l+2) := by
  by_cases h : i = 0
  · subst i
    simp [modelRatio,falling]
    split <;> positivity
  obtain ⟨L,hL,hr⟩ := certificate_index (p := p) ht (by omega : 1 ≤ i) hb
  refine le_trans ?_ (ratio_at_comparison_point hr hL (by omega)).le
  unfold modelRatio
  rw [sum_div,sum_div]
  apply sum_le_sum
  intro b hbi
  have he : (p.l : ℚ)-1 = ↑(p.l-1 : ℕ) := by rw [Nat.cast_sub p.one_le_l,Nat.cast_one]
  have hlow := p.lower_gap
  have hd : (32*(p.l : ℚ)+4)/25 ≤ p.d := by
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<25)).mpr
    exact_mod_cast (show 32*p.l+4 ≤ p.d*25 by omega)
  rw [mul_div_assoc,mul_div_assoc _ (falling _ b)]
  apply mul_le_mul_of_nonneg_left
  · exact term_antitone (by linarith [Nat.cast_nonneg (α := ℚ) p.l]) hd
      (by exact_mod_cast (show i+1 ≤ p.l from hi)) (by exact mem_range.mp hbi |> Nat.le_of_lt_succ)
  · rw [he,falling_nat]
    positivity

end FranklWangUniform
