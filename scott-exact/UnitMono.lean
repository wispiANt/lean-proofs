module

public import TransferUnit

@[expose] public section

/-! The binomial factor in the normalized transfer unit is decreasing in
the rank at both transferred indices. Keep it together across a block. -/
open Set
namespace TwoColours.Cells.Quad
open Reduced

noncomputable def coefficient (n j : ℕ) :=
  ((n-1).choose j:ℝ) / ((n:ℝ)^j * (↑(n-j:ℕ):ℝ))

lemma one {n : ℕ} (hn : 1 < n) : coefficient n 1 = 1/(n:ℝ) := by
  have h : 0 < (↑(n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  rw [coefficient,Nat.choose_one_right,pow_one]
  field_simp

lemma two {n : ℕ} (hn : 2 < n) : coefficient n 2 = ((n:ℝ)-1)/(2*n^2) := by
  have hc := Nat.choose_succ_right_eq (n-1) 1
  rw [Nat.choose_one_right,show n-1-1 = n-2 by omega] at hc
  have he : (((n-1).choose 2:ℕ):ℝ)*2 = (↑(n-1:ℕ):ℝ)*(↑(n-2:ℕ):ℝ) := by
    exact_mod_cast hc
  have h : 0 < (↑(n-2:ℕ):ℝ) := by exact_mod_cast (show 0 < n-2 by omega)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [coefficient,← show (↑(n-1:ℕ):ℝ) = (n:ℝ)-1 by rw [Nat.cast_sub (by omega),Nat.cast_one]]
  field_simp
  linarith

lemma coefficient_anti {n H j : ℕ} (hj : j ∈ Icc (1:ℕ) 2) (hn : 2 < n) (hu : n ≤ H) :
    coefficient H j ≤ coefficient n j := by
  have hl : 2 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ H := by exact_mod_cast hu
  have h0 : 0 < (n:ℝ) := by linarith
  have h1 := h0.trans_le hh
  rcases hj with ⟨hj,hj'⟩
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · rw [one (n := H) (by omega),one (n := n) (by omega)]
    exact one_div_le_one_div_of_le h0 hh
  rw [two (n := H) (by omega),two hn,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 0 ≤ (n:ℝ)*H-n-H := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n-2 by linarith) (show (0:ℝ) ≤ H-2 by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hh) he]

lemma unit_anti {r H j : ℕ} {h : ℝ} (hj : j ∈ Icc (1:ℕ) 2) (hr : 2 < r-1)
    (hu : r-1 ≤ H) (hh : 0 < h) (hq : h < 1) : unit (H+1) j h ≤ unit r j h := by
  have eqn (s : ℕ) (hs : 2 < s-1) :
      unit s j h = (4*h*(1-h))^s * coefficient (s-1) j / (h^2*(1-h)^(j+1)) := by
    rw [unit_eq (hj.2.trans_lt hs) hh hq,coefficient]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [eqn _ (by omega),eqn _ hr,Nat.add_sub_cancel]
  have hp := sub_pos.mpr hq
  refine div_le_div_of_nonneg_right (mul_le_mul ?_ (coefficient_anti hj hr hu)
    (by unfold coefficient; positivity) (by positivity)) (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (by nlinarith [sq_nonneg (2*h-1)]) (by omega)

theorem sharp {r H j : ℕ} {h : ℝ} {a b : Fr} (prec : ℕ) (hj : j ∈ Icc (1:ℕ) 2)
    (hr : 2 < r-1) (hu : r-1 ≤ H)
    (hh : 0 < h) (hq : h < 1) (he : h ∈ Icc a.val b.val) (hb : b.val ≤ 1) :
    (unitLo H H j prec a b).val ≤ unit r j h := by
  have h2 := hj.2
  exact (unitLo_ok (r := H+1) prec (by omega) (by omega) (by omega) hh hq he hb).trans
    (unit_anti hj hr hu hh hq)

end TwoColours.Cells.Quad
