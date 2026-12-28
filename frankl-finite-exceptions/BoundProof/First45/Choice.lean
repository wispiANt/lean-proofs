module

public import Joined.First45.Hyper
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open Finset LastStretch
namespace First45
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Finset ℕ} {K M : ℕ} {α : ℝ}

theorem bern {κ u : ℝ} (hκ : 1 ≤ κ) (hu : 0 ≤ u) : 1 + κ * (Real.exp u - 1) ≤ Real.exp (κ * u) := by
  have h := one_add_mul_self_le_rpow_one_add (s := Real.exp u - 1) (by linarith [Real.exp_pos u]) hκ
  rwa [add_sub_cancel, ← Real.exp_mul, mul_comm u κ] at h

theorem part_mgf {W : Finset ℕ} (hW : W ⊆ V) (hK : K ≤ V.card) {T : Finset (Finset ℕ)} (hT : T ⊆ V.powersetCard K)
    {κ x : ℝ} (hκ : 1 ≤ κ) (hc : (V.card.choose K : ℝ) ≤ κ * T.card) (hx : 1 ≤ x) :
    ∑ A ∈ T, x ^ (A ∩ W).card ≤ T.card * Real.exp (κ * ((x - 1) * (K * W.card / V.card))) := by
  set u := (x - 1) * (K * W.card / V.card : ℝ) with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
  have h1 := mgf_exp hW hK (by linarith : 0 < x)
  have hC := choose_pos' hK
  unfold avg at h1
  rw [div_le_iff₀ hC] at h1
  have h2 : ∑ A ∈ T, (x ^ (A ∩ W).card - 1) ≤ ∑ A ∈ V.powersetCard K, (x ^ (A ∩ W).card - 1) :=
    sum_le_sum_of_subset_of_nonneg hT fun A _ _ => sub_nonneg.mpr (one_le_pow₀ hx)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_powersetCard, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h2
  have h3 : 0 ≤ Real.exp u - 1 := by linarith [Real.one_le_exp hu0]
  have h4 := mul_le_mul_of_nonneg_right hc h3
  have h5 := mul_le_mul_of_nonneg_left (bern hκ hu0) (Nat.cast_nonneg (α := ℝ) T.card)
  linarith

theorem geom_small {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c < a) (M : ℕ) :
    ∑ y ∈ range M, c * Real.exp (-(a * ((y:ℝ) + 1))) < 1 := by
  have hq0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have e : ∀ y ∈ range M, c * Real.exp (-(a * ((y:ℝ) + 1))) = c * Real.exp (-a) * Real.exp (-a) ^ y := by
    intro y _
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [sum_congr rfl e, ← mul_sum]
  have h1 : ∑ y ∈ range M, Real.exp (-a) ^ y ≤ 1 / (1 - Real.exp (-a)) := by
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq]
    have : 0 ≤ Real.exp (-a) ^ M := by positivity
    gcongr <;> linarith
  have h2 : a * Real.exp (-a) ≤ 1 - Real.exp (-a) := by
    have h3 := Real.add_one_le_exp a
    have h4 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  calc _ ≤ c * Real.exp (-a) * (1 / (1 - Real.exp (-a))) := by gcongr
    _ = c * Real.exp (-a) / (1 - Real.exp (-a)) := by ring
    _ < 1 := by
      rw [div_lt_one (by linarith)]
      nlinarith

/-- the choice of the parts `A_i` with few elements in every window -/
theorem interiors (hα : 0 < α) (hα1 : α ≤ 1/4) {z₀ : ℕ} (hz : 4/α * Real.log (40/α^2) ≤ z₀) (hK : K ≤ V.card)
    (T : ι → Finset (Finset ℕ)) (hT : ∀ i, T i ⊆ V.powersetCard K) (κ : ι → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    (hc : ∀ i, (V.card.choose K : ℝ) ≤ κ i * (T i).card) (W : ℕ → Finset ℕ) (hW : ∀ y, W y ⊆ V)
    (hd : ∀ y : ℕ, 1 ≤ y → y ≤ M → (∑ i, κ i) * (K * (W y).card / V.card) ≤ (1 - 3/2*α) * y) :
    ∃ A : ι → Finset ℕ, (∀ i, A i ∈ T i) ∧
      ∀ y : ℕ, 1 ≤ y → y ≤ M → ((∑ i, (A i ∩ W y).card : ℕ) : ℝ) ≤ (1 - α) * y + z₀ := by
  by_contra hn
  push Not at hn
  set s := α/4 with hs
  have hs0 : 0 < s := by positivity
  set x := Real.exp s with hx
  have hx1 : 1 ≤ x := Real.one_le_exp hs0.le
  have hx2 : x - 1 ≤ s + s^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_pos hs0]; linarith)
    have := le_abs_self (Real.exp s - 1 - s)
    linarith
  have hTpos : ∀ i, (0:ℝ) < (T i).card := fun i => by
    have := (choose_pos' hK).trans_le (hc i)
    by_contra h
    have h0 : ((T i).card : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  let P := Fintype.piFinset T
  have hP : (P.card : ℝ) = ∏ i, ((T i).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
  have hP0 : (0:ℝ) < P.card := by rw [hP]; exact prod_pos fun i _ => hTpos i
  let w : ℕ → ℝ := fun y => Real.exp (-(s * ((1-α) * ((y:ℝ)+1) + z₀)))
  -- every tuple has a bad window
  have h1 : (P.card : ℝ) ≤ ∑ A ∈ P, ∑ y ∈ range M, w y * ∏ i, x ^ (A i ∩ W (y+1)).card := by
    rw [card_eq_sum_ones]; push_cast
    refine sum_le_sum fun A hA => ?_
    obtain ⟨y, y1, y2, y3⟩ := hn A (Fintype.mem_piFinset.mp hA)
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    refine le_trans ?_ (single_le_sum (f := fun y => w y * ∏ i, x ^ (A i ∩ W (y+1)).card) (fun y _ => by positivity)
      (mem_range.mpr (by omega : y < M)))
    simp only [w]
    rw [prod_pow_eq_pow_sum, hx, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.one_le_exp
    push_cast at y3 ⊢
    nlinarith
  rw [sum_comm] at h1
  have h2 : ∀ y ∈ range M, ∑ A ∈ P, w y * ∏ i, x ^ (A i ∩ W (y+1)).card ≤
      P.card * (α^2/40 * Real.exp (-(α^2/16 * ((y:ℝ)+1)))) := by
    intro y hy
    rw [← mul_sum, ← prod_univ_sum T (fun i A => x ^ (A ∩ W (y+1)).card)]
    have h3 : ∏ i, ∑ A ∈ T i, x ^ (A ∩ W (y+1)).card ≤
        ∏ i, ((T i).card * Real.exp (κ i * ((x - 1) * (K * (W (y+1)).card / V.card)))) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by positivity) fun i _ => part_mgf (hW _) hK (hT i) (hκ i) (hc i) hx1
    rw [prod_mul_distrib, ← hP, ← Real.exp_sum, ← sum_mul] at h3
    have h4 := hd (y+1) (by omega) (by have := mem_range.mp hy; omega)
    push_cast at h4
    have h5 : (∑ i, κ i) * ((x - 1) * (K * (W (y+1)).card / V.card)) ≤ (s + s^2) * ((1 - 3/2*α) * (y+1)) := by
      calc _ = (x - 1) * ((∑ i, κ i) * (K * (W (y+1)).card / V.card)) := by ring
        _ ≤ (x - 1) * ((1 - 3/2*α) * (y+1)) := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right hx2 (mul_nonneg (by linarith) (by positivity))
    have h6 : s * z₀ ≥ Real.log (40/α^2) := by
      have := mul_le_mul_of_nonneg_left hz hs0.le
      have e : s * (4/α * Real.log (40/α^2)) = Real.log (40/α^2) := by rw [hs]; field_simp
      linarith
    have h7 : Real.exp (-(s * z₀)) ≤ α^2/40 := by
      calc _ ≤ Real.exp (-Real.log (40/α^2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hy0 : (0:ℝ) ≤ (y:ℝ) + 1 := by positivity
    calc _ ≤ w y * (P.card * Real.exp ((s + s^2) * ((1 - 3/2*α) * (y+1)))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = P.card * (Real.exp (-(s * z₀)) * Real.exp ((s + s^2) * ((1 - 3/2*α) * (y+1)) - s * ((1-α) * (y+1)))) := by
          simp only [w]
          rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          gcongr
          rw [hs]
          have : 0 ≤ α^3 * ((y:ℝ)+1) := by positivity
          nlinarith
  have h8 := h1.trans (sum_le_sum h2)
  rw [← mul_sum] at h8
  have h9 := geom_small (a := α^2/16) (c := α^2/40) (by positivity) (by positivity) (by
    have : 0 < α^2 := by positivity
    linarith) M
  nlinarith

end First45
