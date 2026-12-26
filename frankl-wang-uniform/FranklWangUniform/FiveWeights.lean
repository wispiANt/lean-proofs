module

public import FranklWangUniform.ReduceSupport
public import FranklWangUniform.ModelRatio

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {p : EndpointParameters} {j i : ℕ}

def base (p : EndpointParameters) (i : ℕ) :=
  coeff p * wt p 5 p.l i - ∑ j ∈ penaltyRanks p, penalty p j * wt p 5 j i

def H (p : EndpointParameters) (i : ℕ) := wt p 5 (p.l+1) i
def V (p : EndpointParameters) := base p 2 - base p 3

theorem wt_desc {a b : ℕ} (hj : j ≤ p.q) (hw : a+b ≤ p.q) :
    wt p (a+b) j a * (p.q.descFactorial (a+b) : ℚ) =
      (j.descFactorial a : ℚ) * (p.q-j).descFactorial b := by
  have e := trace_identity hj hw
  have h : (0 : ℚ) < p.q.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [wt,div_mul_eq_mul_div,div_eq_iff h.ne',mul_comm _ (↑(p.q.choose j) : ℚ),← mul_assoc]
  exact_mod_cast e

theorem rho_bound (hd : 6 ≤ p.d) :
    (↑(p.d-1 : ℕ) : ℚ)/p.l ≤ 19/14 := by
  have := p.lower_l
  obtain ⟨hl,_,h⟩ := p.large hd
  have hp : (0 : ℚ) < p.l := by exact_mod_cast (by omega : 0 < p.l)
  rw [div_le_div_iff₀ hp (by norm_num)]
  exact_mod_cast (show (p.d-1)*14 ≤ 19*p.l by omega)

theorem desc_mono {a b k : ℕ} (h : a ≤ b) : a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h _) ih

theorem desc_bound (hd : 6 ≤ p.d) (hj : j ∈ penaltyRanks p) (hi : i = 3 ∨ i = 4) :
    j.descFactorial i ≤ 6 * p.l.descFactorial i := by
  have h := p.lower_l
  obtain ⟨hl,_,h'⟩ := p.large hd
  obtain ⟨lo,hu⟩ := mem_Ico.mp hj
  by_cases he : p.l ≤ 5
  · have := desc_mono (k := i) (show j ≤ p.l+1 by omega)
    apply this.trans
    rcases hi with rfl|rfl <;> interval_cases p.l <;> decide
  have a : 14*j ≤ 19*p.l := by omega
  have b : 7*(j-1) ≤ 10*(p.l-1) := by omega
  have c : 28*(j-2) ≤ 43*(p.l-2) := by omega
  have e : 7*(j-3) ≤ 12*(p.l-3) := by omega
  have f := Nat.mul_le_mul c (Nat.mul_le_mul b a)
  rcases hi with rfl|rfl
  · simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
    linarith only [f,Nat.zero_le ((p.l-2)*((p.l-1)*p.l))]
  · simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
    linarith only [Nat.mul_le_mul e f,Nat.zero_le ((p.l-3)*((p.l-2)*((p.l-1)*p.l)))]

theorem base_pos (hd : 6 ≤ p.d) (hi : i = 3 ∨ i = 4) : 0 < base p i := by
  obtain ⟨hl,_,_⟩ := p.large hd
  have hq : p.q = p.d+p.l := rfl
  have hw : i+(5-i) ≤ p.q := by omega
  have h₀ : (0 : ℚ) < p.q.descFactorial (i+(5-i)) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hw
  have bound (j) (hj : j ∈ penaltyRanks p) :
      penalty p j * wt p 5 j i ≤ penalty p j * (6 * wt p 5 p.l i) := by
    obtain ⟨lo,hu⟩ := mem_Ico.mp hj
    apply mul_le_mul_of_nonneg_left _ (by unfold penalty; positivity)
    apply le_of_mul_le_mul_right _ h₀
    have e := wt_desc (p := p) (show j ≤ p.q by omega) hw
    have e' := wt_desc (p := p) (show p.l ≤ p.q by omega) hw
    rw [show i+(5-i) = 5 by omega] at e e' ⊢
    rw [e,mul_assoc,e',← mul_assoc]
    exact_mod_cast Nat.mul_le_mul (desc_bound hd hj hi)
      (desc_mono (show p.q-j ≤ p.q-p.l by omega))
  have hsum := sum_le_sum bound
  rw [← sum_mul,TailData.penalty_sum] at hsum
  have hwt := wt_pos (p := p) (by omega : i ≤ p.l) (by omega : p.l-i ≤ p.q-5) (by omega)
  rw [base,coeff]
  nlinarith only [hsum,hwt,mul_le_mul_of_nonneg_right (rho_bound hd) hwt.le]

end
end FranklWangUniform.Local
