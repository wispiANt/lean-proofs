module

public import FixedProof.Packets.OneRow
public import FixedProof.LastTools.Indep

@[expose] public section

/-!
# The cutoff of `V ≥ 0` has mean `O(τ)`
-/

open Finset LastTools

namespace Packets

/-- a number of `[0, 1]` is approximated by the proportion of the levels below it -/
lemma levels {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {N : ℕ} (hN : 0 < N) :
    |g - 1 / N * ∑ k ∈ Icc 1 N, ind ((k : ℝ) / N ≤ g)| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∑ k ∈ Icc 1 N, ind ((k : ℝ) / N ≤ g) = (⌊N * g⌋₊ : ℝ) := by
    unfold ind
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Icc 1 N).filter (fun k : ℕ => (k : ℝ) / N ≤ g) = Icc 1 ⌊N * g⌋₊ := by
      ext k
      rw [mem_filter, mem_Icc, mem_Icc, div_le_iff₀ hN', Nat.le_floor_iff (by positivity), mul_comm g]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        have : (k : ℝ) ≤ N := c.trans (mul_le_of_le_one_right hN'.le h1)
        exact ⟨⟨a, by exact_mod_cast this⟩, c⟩
    rw [this, Nat.card_Icc]; simp
  rw [e]
  have h2 := Nat.floor_le (by positivity : 0 ≤ N * g)
  have h3 := Nat.lt_floor_add_one (N * g)
  have e2 : g - 1 / N * (⌊N * g⌋₊ : ℝ) = 1 / N * (N * g - ⌊N * g⌋₊) := by field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N), abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

namespace World
variable {r : ℕ} [NeZero r] {X : World r}

lemma um_ind_le (z : ℝ) : |um (fun x => ind (X.V x ≤ z)) - Phi z| ≤ 8 * X.τ ∧ |um (fun x => ind (-X.V x ≤ z)) - Phi z| ≤ 8 * X.τ := by
  have hm : ∀ p, cmean (fun _ : Fin r => 1 / (r : ℝ)) (X.v p) = 0 := fun p => by simp only [cmean, ← mul_sum, X.v0 p, mul_zero]
  have hs : ∑ p, cmean (fun _ : Fin r => 1 / (r : ℝ)) (fun j => X.v p j ^ 2) = 1 :=
    (sum_congr rfl fun p _ => X.var_u p).trans X.sum_var
  constructor
  · exact indep_kolmogorov X.U_isProb hm hs X.hτ z
  · have := indep_kolmogorov X.U_isProb (Y := fun p j => -X.v p j) (fun p => by
      simp only [cmean, mul_neg, sum_neg_distrib, ← mul_sum, X.v0 p, mul_zero, neg_zero]) (by simpa only [neg_sq] using hs)
      (fun p j => by rw [abs_neg]; exact X.hτ p j) z
    refine le_trans (le_of_eq ?_) this
    congr 1; congr 1
    unfold um ind V; simp only [sum_neg_distrib]

/-- intervals on both sides of zero have nearly the same probability -/
lemma both_sides {z : ℝ} (hz : 0 ≤ z) :
    |um (fun x => (ind (0 ≤ X.V x) - ind (X.V x < 0)) * ind (|X.V x| ≤ z))| ≤ 32 * X.τ := by
  have e : ∀ x, (ind (0 ≤ X.V x) - ind (X.V x < 0)) * ind (|X.V x| ≤ z) =
      ind (X.V x ≤ z) + 2 * ind (-X.V x ≤ 0) - 1 - ind (-X.V x ≤ z) := by
    intro x
    unfold ind
    simp only [neg_nonpos, abs_le]
    rcases le_or_gt 0 (X.V x) with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), ite_eq_left (c := -X.V x ≤ z) (by linarith)]
      by_cases h2 : X.V x ≤ z
      · rw [ite_eq_left ⟨by linarith, h2⟩, ite_eq_left h2]; norm_num
      · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2]; norm_num
    · rw [ite_eq_right (not_le.2 h), ite_eq_left h, ite_eq_left (c := X.V x ≤ z) (by linarith)]
      by_cases h2 : -X.V x ≤ z
      · rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_left h2]; norm_num
      · rw [ite_eq_right fun h => h2 (by linarith [h.1]), ite_eq_right h2]; norm_num
  simp only [e]
  rw [um_sub, um_sub, um_add, um_mul, um_one]
  have h1 := abs_le.1 (um_ind_le (X := X) z).1; have h2 := abs_le.1 (um_ind_le (X := X) z).2; have h3 := abs_le.1 (um_ind_le (X := X) 0).2
  rw [Phi_zero] at h3
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- monotone functions of `|V|` -/
lemma sgn_exp {s : ℝ} (hs : 0 < s) : |um (fun x => (ind (0 ≤ X.V x) - ind (X.V x < 0)) * Real.exp (-(s * |X.V x|)))| ≤ 33 * X.τ := by
  have hτ := X.τ_pos
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / X.τ)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  have hN2 : 1 / (N : ℝ) ≤ X.τ := by rw [div_le_iff₀ hN0]; rw [div_le_iff₀ hτ] at hN; linarith
  set σ : (X.ι → Fin r) → ℝ := fun x => ind (0 ≤ X.V x) - ind (X.V x < 0) with hσ
  have σ1 : ∀ x, |σ x| ≤ 1 := fun x => by simp only [hσ]; unfold ind; split_ifs <;> norm_num
  set S : (X.ι → Fin r) → ℝ := fun x => 1 / N * ∑ k ∈ Icc 1 N, ind ((k : ℝ) / N ≤ Real.exp (-(s * |X.V x|))) with hS
  have h1 : |um (fun x => σ x * Real.exp (-(s * |X.V x|))) - um fun x => σ x * S x| ≤ X.τ := by
    rw [← um_sub]
    refine (um_abs _).trans ((um_mono fun x => ?_).trans (um_one X.τ).le)
    rw [← mul_sub, abs_mul]
    have := levels (Real.exp_pos (-(s * |X.V x|))).le (Real.exp_le_one_iff.2 (by have := abs_nonneg (X.V x); nlinarith)) hN1
    exact (mul_le_of_le_one_left (abs_nonneg _) (σ1 x)).trans (this.trans hN2)
  have h2 : |um fun x => σ x * S x| ≤ 32 * X.τ := by
    have e : um (fun x => σ x * S x) = 1 / N * ∑ k ∈ Icc 1 N, um fun x => σ x * ind (|X.V x| ≤ -Real.log ((k : ℝ) / N) / s) := by
      rw [← um_sum, ← um_mul]; congr 1; funext x
      simp only [hS]
      rw [mul_left_comm, mul_sum]; congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have hk0 : (0 : ℝ) < (k : ℝ) / N := div_pos (by exact_mod_cast hk.1) hN0
      congr 1; refine ind_congr ?_
      rw [← Real.log_le_iff_le_exp hk0, le_div_iff₀ hs]
      constructor <;> intro h <;> linarith
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    have b : ∀ k ∈ Icc 1 N, |um fun x => σ x * ind (|X.V x| ≤ -Real.log ((k : ℝ) / N) / s)| ≤ 32 * X.τ := fun k hk => by
      rw [mem_Icc] at hk
      refine both_sides (div_nonneg (neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)) hs.le)
      rw [div_le_one hN0]; exact_mod_cast hk.2
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum b)) (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; field_simp
  have := abs_add_le (um (fun x => σ x * Real.exp (-(s * |X.V x|))) - um fun x => σ x * S x) (um fun x => σ x * S x)
  rw [sub_add_cancel] at this
  linarith

/-- constant of the centring -/
noncomputable def cZ (r : ℕ) : ℝ := 5 * cG * √(cE r) + 1280 * cG ^ 2 + 1 + 100 * cG ^ 2

/-- **The mean of the cutoff of `V ≥ 0`** -/
theorem t0_mean (j : Fin r) : |X.E (X.t X.B0 j)| ≤ cZ r * X.τ := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hG := cG_ge
  have mB : ∀ x, x ∈ X.B0 ↔ 0 ≤ X.V x := fun x => by simp [B0]
  set g : ℤ → (X.ι → Fin r) → ℝ := fun u x => if u ≤ 0 then -ind (X.V x < 0) else ind (0 ≤ X.V x) with hg
  have g1 : ∀ u x, |g u x| ≤ 1 := fun u x => by simp only [hg]; unfold ind; split_ifs <;> norm_num
  set G : ℤ → ℝ := fun u => um fun x => Bd (X.η * u) (X.V x) * g u x with hGd
  -- exact terms
  have e1 : X.E (X.t X.B0 j) = ∑ u ∈ X.win, X.η * um fun x => X.A (X.η * u) x * g u x := by
    have : X.E (X.t X.B0 j) = ∑ u ∈ X.win, X.η * X.E fun ω => X.bet X.B0 u (X.Y j 0 u ω) := by
      simp only [← X.E_mul, ← X.E_sum]; congr 1; funext ω
      unfold t; rw [X.T_eq, mul_sum]; simp only [zero_add]
    rw [this]
    refine sum_congr rfl fun u hu => ?_
    rw [law0 j (win_N hu) (X.bet X.B0 u)]; congr 2; funext x; congr 1
    simp only [hg]; unfold bet; rw [ind_congr (mB x)]
    by_cases h0 : u ≤ 0
    · rw [ite_eq_left h0, ind_true h0]; unfold ind
      rcases le_or_gt 0 (X.V x) with h | h
      · simp [h, not_lt.2 h]
      · simp [h, not_le.2 h]
    · rw [ite_eq_right h0, ind_false h0, sub_zero]
  -- replace the density
  have e2 : |X.E (X.t X.B0 j) - ∑ u ∈ X.win, X.η * G u| ≤ 5 * cG * √(cE r) * X.τ := by
    rw [e1, ← sum_sub_distrib]
    have b : ∀ u ∈ X.win, |X.η * um (fun x => X.A (X.η * u) x * g u x) - X.η * G u| ≤ cG * (√(cE r) * X.τ) * (X.η * w (X.η * u)) := by
      intro u hu
      have hw := w_pos (X.η * u)
      rw [← mul_sub, abs_mul, abs_of_pos hη, hGd, ← um_sub]
      have k : ∀ x, |X.A (X.η * u) x * g u x - Bd (X.η * u) (X.V x) * g u x| ≤ cG * w (X.η * u) * X.Er x := by
        intro x
        have hE := X.Er_nonneg x
        by_cases hz : g u x = 0
        · rw [hz]; simp only [mul_zero, sub_self, abs_zero]; positivity
        · have reg : 0 ≤ X.η * u * X.V x := by
            simp only [hg] at hz
            by_cases h0 : u ≤ 0
            · rw [ite_eq_left h0] at hz
              have : X.V x < 0 := by by_contra hc; exact hz (by rw [ind_false hc, neg_zero])
              have : X.η * (u : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (by exact_mod_cast h0)
              nlinarith
            · rw [ite_eq_right h0] at hz
              have : 0 ≤ X.V x := by by_contra hc; exact hz (ind_false hc)
              have : 0 ≤ X.η * (u : ℝ) := mul_nonneg hη.le (by exact_mod_cast (not_le.1 h0).le)
              positivity
          rw [← sub_mul, abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (g1 u x)).trans ((X.AB (X.win_s hu) x (by linarith [abs_nonneg (X.η * (u : ℝ))])).trans ?_)
          gcongr; exact pow_le_of_le_one hw.le (w_le_one _) (by norm_num)
      have := (um_abs _).trans (um_mono k)
      rw [um_mul] at this
      calc _ ≤ X.η * (cG * w (X.η * u) * um X.Er) := by gcongr
        _ ≤ X.η * (cG * w (X.η * u) * (√(cE r) * X.τ)) := by have := um_Er (X := X); gcongr
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
    rw [← mul_sum]
    have := sum_w hη X.η_le_one X.win
    calc _ ≤ cG * (√(cE r) * X.τ) * 5 := by gcongr
      _ = _ := by ring
  -- the far part
  have Gb : ∀ u : ℤ, |G u| ≤ Real.exp (-((X.η * u) ^ 2 / 2)) := by
    intro u
    refine (um_abs _).trans ((um_mono fun x => ?_).trans (um_one _).le)
    by_cases hz : g u x = 0
    · rw [hz, mul_zero, abs_zero]; positivity
    have reg : 0 ≤ X.η * u * X.V x := by
      simp only [hg] at hz
      by_cases h0 : u ≤ 0
      · rw [ite_eq_left h0] at hz
        have : X.V x < 0 := by by_contra hc; exact hz (by rw [ind_false hc, neg_zero])
        have : X.η * (u : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (by exact_mod_cast h0)
        nlinarith
      · rw [ite_eq_right h0] at hz
        have : 0 ≤ X.V x := by by_contra hc; exact hz (ind_false hc)
        have : 0 ≤ X.η * (u : ℝ) := mul_nonneg hη.le (by exact_mod_cast (not_le.1 h0).le)
        positivity
    have hB : 0 < Bd (X.η * u) (X.V x) := Real.exp_pos _
    rw [abs_mul, abs_of_pos hB]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (g1 u x)).trans (Real.exp_le_exp.2 ?_)
    linarith
  have far : |∑ u ∈ Ioo (-(X.B : ℤ)) (-X.L), X.η * G u| ≤ 1280 * cG ^ 2 * X.τ := by
    have b : ∀ u ∈ Ioo (-(X.B : ℤ)) (-X.L), |X.η * G u| ≤ cG ^ 2 * (256 * X.τ) * (X.η * w (X.η * u)) := by
      intro u hu
      have h1 := X.w_far (X.far_mem hu); have hw := w_pos (X.η * u); have h3 := w_le_one (X.η * u)
      rw [abs_mul, abs_of_pos hη]
      calc _ ≤ X.η * (cG ^ 2 * w (X.η * u) ^ 8) := by gcongr; exact (Gb u).trans (half_gauss _)
        _ = X.η * cG ^ 2 * w (X.η * u) ^ 4 * w (X.η * u) * w (X.η * u) ^ 3 := by ring
        _ ≤ X.η * cG ^ 2 * (256 * X.τ) * w (X.η * u) * 1 := by gcongr; exact pow_le_one₀ hw.le h3
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
    rw [← mul_sum]
    have := sum_w hη X.η_le_one (Ioo (-(X.B : ℤ)) (-X.L))
    calc _ ≤ cG ^ 2 * (256 * X.τ) * 5 := by gcongr
      _ = _ := by ring
  -- the symmetric part
  have pair : ∀ u : ℤ, 0 < u → |G u + G (-u)| ≤ cG ^ 2 * w (X.η * u) * (33 * X.τ) := by
    intro u hu
    have hs : 0 < X.η * (u : ℝ) := mul_pos hη (by exact_mod_cast hu)
    have e : G u + G (-u) = Real.exp (-((X.η * u) ^ 2 / 2)) * um fun x => (ind (0 ≤ X.V x) - ind (X.V x < 0)) * Real.exp (-(X.η * u * |X.V x|)) := by
      simp only [hGd]
      rw [← um_add, ← um_mul]; congr 1; funext x
      simp only [hg]; rw [ite_eq_right (by omega), ite_eq_left (by omega : -u ≤ 0), Bd_split, Bd_split]
      push_cast
      unfold ind
      rcases le_or_gt 0 (X.V x) with h | h
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), abs_of_nonneg h]; ring
      · rw [ite_eq_right (not_le.2 h), ite_eq_left h, abs_of_neg h]
        rw [show (X.η * -(u : ℝ)) ^ 2 = (X.η * u) ^ 2 by ring, show X.η * -(u : ℝ) * X.V x = X.η * u * -X.V x by ring]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hw := w_pos (X.η * u)
    refine mul_le_mul ((half_gauss _).trans ?_) (sgn_exp hs) (abs_nonneg _) (by positivity)
    gcongr; exact pow_le_of_le_one hw.le (w_le_one _) (by norm_num)
  have sym : |∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * G u| ≤ X.τ + 100 * cG ^ 2 * X.τ := by
    have flip : ∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * G u = ∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * G (-u) :=
      sum_nbij' (fun u => -u) (fun u => -u) (fun u hu => by rw [mem_Icc] at hu ⊢; omega) (fun u hu => by rw [mem_Icc] at hu ⊢; omega)
        (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun u _ => by rw [neg_neg])
    have dbl : 2 * ∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * G u = ∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * (G u + G (-u)) := by
      simp only [mul_add, sum_add_distrib]; rw [← flip]; ring
    have b : ∀ u ∈ Icc (-(X.L : ℤ)) X.L, |X.η * (G u + G (-u))| ≤ (if u = 0 then 2 * X.τ else 0) + cG ^ 2 * (33 * X.τ) * (X.η * w (X.η * u)) := by
      intro u _
      rw [abs_mul, abs_of_pos hη]
      have hw := w_pos (X.η * u)
      rcases lt_trichotomy u 0 with h | rfl | h
      · rw [ite_eq_right h.ne, zero_add, add_comm]
        have := pair (-u) (by omega)
        rw [neg_neg] at this; push_cast at this
        rw [show X.η * -(u : ℝ) = -(X.η * u) by ring, w_neg] at this
        refine (mul_le_mul_of_nonneg_left this hη.le).trans (le_of_eq (by ring))
      · rw [ite_eq_left rfl]
        have h1 := Gb 0
        simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero] at h1
        rw [neg_zero]
        have h2 : |G 0 + G 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        have h3 : X.η ≤ X.τ := X.ητ
        have : 0 ≤ cG ^ 2 * (33 * X.τ) * (X.η * w (X.η * (0 : ℤ))) := by positivity
        nlinarith [abs_nonneg (G 0 + G 0)]
      · rw [ite_eq_right h.ne', zero_add]
        refine (mul_le_mul_of_nonneg_left (pair u h) hη.le).trans (le_of_eq (by ring))
    have h4 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum b)
    rw [← dbl, sum_add_distrib, ← mul_sum _ _ (cG ^ 2 * (33 * X.τ)), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
    have h5 : ∑ u ∈ Icc (-(X.L : ℤ)) X.L, (if u = 0 then 2 * X.τ else 0) ≤ 2 * X.τ := by
      rw [sum_ite_eq']; split_ifs <;> linarith
    have h6 := sum_w hη X.η_le_one (Icc (-(X.L : ℤ)) X.L)
    have h7 : cG ^ 2 * (33 * X.τ) * ∑ u ∈ Icc (-(X.L : ℤ)) X.L, X.η * w (X.η * u) ≤ cG ^ 2 * (33 * X.τ) * 5 := by gcongr
    have h8 : 0 ≤ cG ^ 2 * X.τ := by positivity
    linarith
  rw [X.win_split fun u => X.η * G u] at e2
  unfold cZ
  have a1 := abs_le.1 e2; have a2 := abs_le.1 far; have a3 := abs_le.1 sym
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end World
end Packets
