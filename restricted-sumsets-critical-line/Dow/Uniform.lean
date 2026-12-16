module

public import Dow.Exact
public import Dow.Growth
public import Dow.ColorBounds

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Three simultaneous sufficient conditions for the large-gap estimate. -/
open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {h r : ℕ}

set_option exponentiation.threshold 1600

omit [Fact p.Prime] in
private lemma log_budget (hp : 3 ≤ p)
    (hh : 10^1550*(r : ℝ)*Real.log p ≤ h) :
    10^1550*r ≤ h ∧ 10^10*(Nat.log 2 p+2)*r ≤ h := by
  have hlog : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by
      have : (3:ℝ) ≤ p := by exact_mod_cast hp
      linarith)
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hg := (binary_log_bounds p).1
  rw [Real.logb,le_div_iff₀ (by linarith : 0 < Real.log 2)] at hg
  have hg' : (Nat.log 2 p : ℝ)+2 ≤ 4 * Real.log p := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 p))]
  constructor
  · have hle := (le_mul_of_one_le_right (by positivity) hlog).trans hh
    exact_mod_cast hle
  · have hc : (10:ℝ)^10*4 ≤ 10^1550 := by
      apply le_trans (b := (10:ℝ)^11) (by norm_num)
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hle : (10:ℝ)^10*((Nat.log 2 p : ℝ)+2)*r ≤ h := calc
      _ ≤ 10^10*(4*Real.log p)*r := by gcongr
      _ = (10^10*4)*r*Real.log p := by ring
      _ ≤ 10^1550*r*Real.log p := by gcongr
      _ ≤ _ := hh
    exact_mod_cast hle

/-- The logarithmic gap is common to all three alternatives. -/
theorem exact_ordered_uniform (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hr : 0 < r) (hs : #X + #Y + h = p) (hxy : #X ≤ #Y)
    (hh : 10^1550*(r : ℝ)*Real.log p ≤ h)
    (hcase : 5^(10^1550*r) < p ∨ (10^1550*r ≤ #X+#Y ∧ 10^1550*r^2 ≤ h) ∨
      10^1550*(r : ℝ)*Real.log p ≤ ((#X + #Y : ℕ) : ℝ)) :
    #D ≤ h+2*r+1 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hp : 3 ≤ p := by
    have hr' : (0:ℝ) < r := by positivity
    have hlog := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp2)
    have hpos : 0 < h := by exact_mod_cast (show (0:ℝ) < h from lt_of_lt_of_le (by positivity) hh)
    have := card_pos.mpr hx
    have := card_pos.mpr hy
    omega
  obtain ⟨h1,h2⟩ := log_budget hp hh
  have h3 : 10^10*r*(Nat.log 2 p) + 2*10^10*r ≤ h := by
    convert h2 using 1
    ring
  have h4 : 10^1550*r ≤ #X+#Y ∨ 5^(10^1550*r) < p := by
    rcases hcase with ht|⟨ht,_⟩|ht
    · exact Or.inr ht
    · exact Or.inl ht
    · exact Or.inl (log_budget hp ht).1
  refine exact_upper hx hy hd hr hs hxy h1 h4 ?_ ?_
  · rcases hcase with ht|⟨_,ht⟩|ht
    · apply Or.inl
      apply large_prime_gap hr ht
      exact le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg r) (one_le_pow₀ (by norm_num)))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))) hh
    · exact Or.inl (by omega)
    · have h5 := (log_budget hp ht).2
      right; right
      have := Nat.mul_le_mul_right r (show 2 ≤ Nat.log 2 p + 2 by omega)
      rw [mul_assoc (10^9)]
      rw [mul_assoc (10^10)] at h2 h5
      omega
  · have he := exceptional_card (hd.mono (filter_subset
        (fun i => h < 10000 * #(fiber X Y i)) D)) (h := h)
        (by rw [ZMod.card, hs]) hr (fun _ hi => (mem_filter.mp hi).2)
    rw [ZMod.card] at he
    simp only [mul_assoc] at h3 he
    omega

end Dow
