module

public import Joined.WindowHomogeneous.DetNode
public import Joined.WindowHomogeneous.TopLoss
public import Joined.WindowRepairs.UpperLemma

@[expose] public section

/-! The error integral of 18.7 at a merge above the first groups. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

theorem allowed_add (ε : ℝ) (q a b : ℕ) : allowed ε q a+allowed ε q b ≤ allowed ε q (a+b) := by
  unfold allowed; rw [mul_add]; exact Nat.add_div_le_add_div _ _ _

/-- The test at a group of `n` rows. -/
def groupTest (s : HomogeneousSequence) (i : ℕ) (C₀ ε : ℝ) (q n : ℕ) :
    Row (s.N i) → Prop :=
  GroupPass (support s i) (s.coeff i) C₀ (s.d i) n (allowed ε q n)

def badPool (s : HomogeneousSequence) (i : ℕ) (C₀ ε : ℝ) (q m : ℕ) (U : Row (s.N i)) : Prop :=
  (C₀*m/6 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
    ¬Repairable (support s i) (s.d i) m U (allowed ε q m)

theorem group_merge {s : HomogeneousSequence} {i : ℕ} {C₀ ε : ℝ} (hC₀ : 9 ≤ C₀) {q a b : ℕ}
    (hab : a ≤ 3*b) (hba : b ≤ 3*a) {S T : Row (s.N i)} (h : Disjoint S T)
    (hS : groupTest s i C₀ ε q a S) (hT : groupTest s i C₀ ε q b T) :
    groupTest s i C₀ ε q (a+b) (S ∪ T) ∨ badPool s i C₀ ε q (a+b) (S ∪ T) := by
  by_cases hr : Repairable (support s i) (s.d i) (a+b) (S ∪ T) (allowed ε q (a+b))
  · rcases child_repair hC₀ hab hba h hS hT with h₁ | h₁
    · exact Or.inl ⟨h₁.1,Or.inr hr⟩
    · refine Or.inl ⟨?_,Or.inr hr⟩
      have : (0:ℝ) ≤ (a+b:ℕ) := Nat.cast_nonneg _
      nlinarith [h₁.1]
  · rcases child_repair hC₀ hab hba h hS hT with h₁ | h₁
    · refine Or.inl ⟨h₁.1,Or.inl (h₁.2.resolve_right fun h₂ => hr (h₂.mono (allowed_add ..)))⟩
    · exact Or.inr ⟨⟨h₁.1,h₁.2.1.le⟩,hr⟩

theorem weight_le {h x : ℝ} (hh : h ≤ 3) (hx : 0 ≤ x) : (1+x)^h ≤ 4*(1+x^3) := by
  calc
    (1+x)^h ≤ (1+x)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hh
    _ = (1+x)^3 := by exact_mod_cast Real.rpow_natCast (1+x) 3
    _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (sq_nonneg (x-1))]

/-- `P` below a constant times a Gaussian weight in the size. -/
theorem const_cost {h m H e R τ : ℝ} (hh₀ : 0 ≤ h) (hh : h ≤ 3) (hR : 1 ≤ R) (hH : H = winR R τ)
    (hH₁ : 1 ≤ H) (hm : 41472 ≤ m) (hτ : 0 < τ) (hτ₁ : τ ≤ Real.exp (-1))
    (he : e ≤ 12*Real.exp (-(m*H^2/6912))) (he₀ : 0 ≤ e) :
    (∫ t in -(m*H)..(m*H), (1+|t|)^h*e) ≤ 192*(24*13824^4)*τ^3 := by
  have hx : 1 ≤ m*H := by nlinarith
  have h₁ := size_exp_small (c := 1/6912) (by norm_num) hR 4 (a := m) (by linarith) hτ hτ₁
  rw [← hH,show 1/6912*m*H^2 = m*H^2/6912 by ring] at h₁
  have hc : Continuous fun t : ℝ => (1+|t|)^h*e :=
    ((continuous_const.add continuous_abs).rpow_const fun t => Or.inr hh₀).mul continuous_const
  calc
    _ ≤ ∫ t in -(m*H)..(m*H), (8*(m*H)^3)*e := by
      refine intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => mul_le_mul_of_nonneg_right ?_ he₀
      calc
        (1+|t|)^h ≤ (1+|t|)^(3:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hh
        _ = (1+|t|)^3 := by exact_mod_cast Real.rpow_natCast (1+|t|) 3
        _ ≤ (2*(m*H))^3 := by
          have := abs_le.mpr ht
          gcongr; linarith
        _ = _ := by ring
    _ = 16*(m*H)^4*e := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ 16*(m*H)^4*(12*Real.exp (-(m*H^2/6912))) := by gcongr
    _ = 192*((m*H)^4*Real.exp (-(m*H^2/6912))) := by ring
    _ ≤ 192*((4:ℕ).factorial*(2/(1/6912))^4*τ^3) := by gcongr
    _ = _ := by norm_num [Nat.factorial]; ring

variable {s : HomogeneousSequence} {i : ℕ} {C₀ ε : ℝ} {q a b : ℕ} {H : ℝ}

/-- The failure at half the bottom, for a child. -/
def Child.bottom {N d : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} {n : ℕ}
    (c : Child N d v P H n) : Prop :=
  -(n*H)/2 ≤ c.hi ∧ 1-c.pass (-(n*H)/2) ≤ 4*Real.exp (-(n*H^2/2304))

theorem Child.pass_le {N d : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} {n : ℕ}
    (c : Child N d v P H n) (hn : 0 < n*H) (h : -(n*H)/2 ≤ c.hi) : c.pass (-(n*H)/2) ≤ 1 := by
  have := c.tail (-(n*H)/2) ⟨by linarith,h⟩
  unfold Child.pass
  rw [← this]
  exact measureReal_le_one

/-- The part of the error from the bottoms and the counts. -/
def endErr₂ {N d : ℕ} {v : Fin N → ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (c₁ : Child N d v P₁ H a) (c₂ : Child N d v P₂ H b) : ℝ :=
  (1-c₁.pass (-(a*H)/2)+(Real.exp (-nodeRate d (a+b)/12)+Real.exp (-c₁.l/12)))+
    (1-c₂.pass (-(b*H)/2)+(Real.exp (-nodeRate d (a+b)/12)+Real.exp (-c₂.l/12)))

theorem end_err_bounds {N d : ℕ} {v : Fin N → ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (c₁ : Child N d v P₁ H a) (c₂ : Child N d v P₂ H b) (g : Geo N d a b) (hH : 0 < H)
    (hHd : H^2 ≤ d) (h₁ : c₁.bottom) (h₂ : c₂.bottom) :
    0 ≤ endErr₂ c₁ c₂ ∧ endErr₂ c₁ c₂ ≤ 12*Real.exp (-((a+b:ℕ)*H^2/6912)) := by
  have ha : (0:ℝ) < a := by exact_mod_cast g.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast g.b_pos
  have h₃ := c₁.pass_le (by positivity) h₁.1
  have h₄ := c₂.pass_le (by positivity) h₂.1
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast g.b_pos
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast g.a_pos
  have hab : (a:ℝ) ≤ b+1 := by exact_mod_cast g.ab
  have hba : (b:ℝ) ≤ a+1 := by exact_mod_cast g.ba
  have hH₂ : 0 ≤ H^2 := sq_nonneg H
  refine ⟨by unfold endErr₂; have := Real.exp_pos (-nodeRate d (a+b)/12)
             have := Real.exp_pos (-c₁.l/12); have := Real.exp_pos (-c₂.l/12); linarith,?_⟩
  have ka : (a+b)*H^2 ≤ 3*(a*H^2) := by nlinarith
  have kb : (a+b)*H^2 ≤ 3*(b*H^2) := by nlinarith
  have da : a*H^2 ≤ a*(d:ℝ) := by gcongr
  have db : b*H^2 ≤ b*(d:ℝ) := by gcongr
  have pa := mul_nonneg ha.le hH₂
  have pb := mul_nonneg hb.le hH₂
  have l₁ := c₁.l_ge
  have l₂ := c₂.l_ge
  unfold nodeRate at l₁ l₂
  have e₁ : 4*Real.exp (-(a*H^2/2304)) ≤ 4*Real.exp (-((a+b:ℕ)*H^2/6912)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast; linarith
  have e₂ : 4*Real.exp (-(b*H^2/2304)) ≤ 4*Real.exp (-((a+b:ℕ)*H^2/6912)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast; linarith
  have e₃ : Real.exp (-nodeRate d (a+b)/12) ≤ Real.exp (-((a+b:ℕ)*H^2/6912)) := by
    refine Real.exp_le_exp.mpr ?_
    unfold nodeRate; push_cast; nlinarith
  have e₄ : Real.exp (-c₁.l/12) ≤ Real.exp (-((a+b:ℕ)*H^2/6912)) := by
    refine Real.exp_le_exp.mpr ?_
    push_cast; nlinarith
  have e₅ : Real.exp (-c₂.l/12) ≤ Real.exp (-((a+b:ℕ)*H^2/6912)) := by
    refine Real.exp_le_exp.mpr ?_
    push_cast; nlinarith
  unfold endErr₂
  linarith [h₁.2,h₂.2]

end
end WindowHomogeneous
