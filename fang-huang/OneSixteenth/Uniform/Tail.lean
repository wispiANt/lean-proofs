module
public import OneSixteenth.Uniform.Compare

@[expose] public section


/-! # The closed form for large `n`

For `N ≥ 498` (`n ≥ 500`) and every `2 ≤ q ≤ N-3` there is a dual solution of the uniform
program at the gap `35/1000` and `w₁ ≤ 398/100`, given by explicit formulas, with `x`
replaced by the lower bounds `3 - 3y + z` (`x_pascal`, from Pascal's identity) and
`1 + 2(2q - N)` for `2q > N` (`x_lin`). -/
namespace FangHuang
open Finset

/-! ### Binomial facts -/

theorem choose_dec (N a b : ℕ) (ha : N ≤ 2*a + 1) (hab : a ≤ b) : N.choose b ≤ N.choose a := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases (show a = b+1 ∨ a ≤ b by omega) with h | h
    · rw [h]
    · have h1 := ih h
      have e := Nat.choose_succ_right_eq N b
      have : N.choose (b+1) * (b+1) ≤ N.choose b * (b+1) := by
        rw [e]; exact Nat.mul_le_mul_left _ (by omega)
      have := Nat.le_of_mul_le_mul_right this (by omega)
      omega

theorem choose_between (N i q : ℕ) (h1 : N ≤ i + q) (h2 : i ≤ q) (hq : q ≤ N) :
    N.choose q ≤ N.choose i := by
  rcases le_or_gt N (2*i+1) with h | h
  · exact choose_dec N i q h h2
  · rw [← Nat.choose_symm (show i ≤ N by omega)]
    exact choose_dec N (N-i) q (by omega) (by omega)

/-- `x = 1 + 2S/C`. -/
theorem xv_eq (N q : ℕ) (hq : q ≤ N) :
    xv N q = 1 + 2 * (∑ i ∈ range q, (N.choose i : ℝ)) / N.choose q := by
  have hC := (choose_pos' hq).ne'
  simp only [xv]; rw [lam_one]; push_cast
  field_simp

theorem x_lin (N q : ℕ) (hq : q ≤ N) (h : N < 2*q) : 1 + 2*((2*q:ℝ) - N) ≤ xv N q := by
  rw [xv_eq N q hq]
  have hC := choose_pos' hq
  have hS : ((2*q - N : ℕ) : ℝ) * N.choose q ≤ ∑ i ∈ range q, (N.choose i : ℝ) := by
    have sub : Ico (N-q) q ⊆ range q := fun i hi => by
      simp only [mem_Ico, mem_range] at hi ⊢; omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
    have : ∀ i ∈ Ico (N-q) q, (N.choose q : ℝ) ≤ N.choose i := fun i hi => by
      simp only [mem_Ico] at hi
      exact_mod_cast choose_between N i q (by omega) (by omega) hq
    refine le_trans ?_ (sum_le_sum this)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show q - (N-q) = 2*q - N by omega]
  have e : ((2*q - N : ℕ) : ℝ) = 2*q - N := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at hS
  have : 2*((2*q:ℝ) - N) ≤ 2 * (∑ i ∈ range q, (N.choose i : ℝ)) / N.choose q := by
    rw [le_div_iff₀ hC]; linarith
  linarith

/-- The Pascal bound `x ≥ 1 + (1-y) + (1-2y+z)`. -/
theorem x_pascal (N q : ℕ) (h2 : 2 ≤ q) (hq : q + 1 ≤ N) :
    3 - 3 * yv N q + KK N q 2 ≤ xv N q := by
  have hqN : q ≤ N := by omega
  rw [xv_eq N q hqN]
  have hz := KK_two N q hqN (by omega)
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNq : (q:ℝ) + 1 ≤ N := by exact_mod_cast hq
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast h2
  set C : ℝ := (N.choose q : ℝ) with hCd
  set C1 : ℝ := (N.choose (q-1) : ℝ)
  set C2 : ℝ := (N.choose (q-2) : ℝ)
  have hC : 0 < C := choose_pos' hqN
  have e1 : C * q = C1 * ((N:ℝ) - q + 1) := by
    have := Nat.choose_succ_right_eq N (q-1)
    rw [show q-1+1 = q by omega] at this
    have h' : ((N.choose q * q : ℕ) : ℝ) = ((N.choose (q-1) * (N - (q-1)) : ℕ) : ℝ) := by rw [this]
    push_cast [Nat.cast_sub (show q-1 ≤ N by omega), Nat.cast_sub (show 1 ≤ q by omega)] at h'
    simp only [C, C1]; linarith
  have e2 : C1 * ((q:ℝ) - 1) = C2 * ((N:ℝ) - q + 2) := by
    have := Nat.choose_succ_right_eq N (q-2)
    rw [show q-2+1 = q-1 by omega] at this
    have h' : ((N.choose (q-1) * (q-1) : ℕ) : ℝ) = ((N.choose (q-2) * (N - (q-2)) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub (show q-2 ≤ N by omega), Nat.cast_sub (show 2 ≤ q by omega),
      Nat.cast_sub (show 1 ≤ q by omega)] at h'
    simp only [C1, C2]; linarith
  have hS : C1 + C2 ≤ ∑ i ∈ range q, (N.choose i : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k+2 := ⟨q-2, by omega⟩
    rw [sum_range_succ, sum_range_succ]
    simp only [C1, C2, show k+2-1 = k+1 by omega, show k+2-2 = k by omega]
    have : 0 ≤ ∑ i ∈ range k, (N.choose i : ℝ) := by positivity
    linarith
  -- lower bounds for C1 and C2 in terms of C
  have hA : C * ((q:ℝ) * (N + q - 2)) ≤ C1 * (N * (N - 1)) := by
    -- C1 (N-q+1) = C q and (N+q-2)(N-q+1) ≤ N(N-1)
    have hp : (0:ℝ) < N - q + 1 := by linarith
    have key : C * q * ((N + q - 2) * (N - q + 1)) ≤ C * q * (N * (N-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    rw [e1] at key
    have : C1 * (N - q + 1) * ((N + q - 2)) ≤ C1 * (N * (N-1)) := by
      have h0 : 0 ≤ C1 := by positivity
      nlinarith
    nlinarith
  have hB : C * ((q:ℝ) * (q - 1)) ≤ C2 * (N * (N - 1)) := by
    have hp : (0:ℝ) < N - q + 1 := by linarith
    have hp2 : (0:ℝ) < N - q + 2 := by linarith
    have hc1 : 0 ≤ C1 := by positivity
    have hc2 : 0 ≤ C2 := by positivity
    -- C q (q-1) = C2 (N-q+1)(N-q+2) ≤ C2 N (N-1)
    have eq : C * ((q:ℝ) * (q-1)) = C2 * ((N - q + 1) * (N - q + 2)) := by
      have : C * q * (q-1) = C1 * (N - q + 1) * (q - 1) := by rw [e1]
      calc C * ((q:ℝ) * (q-1)) = C1 * ((q:ℝ) - 1) * (N - q + 1) := by linarith
        _ = C2 * ((N:ℝ) - q + 2) * (N - q + 1) := by rw [e2]
        _ = C2 * ((N - q + 1) * (N - q + 2)) := by ring
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ hc2
    nlinarith
  -- assemble
  have hy : yv N q = ((N:ℝ) - 2*q)/N := rfl
  have hN0 : (0:ℝ) < N := by linarith
  have hN10 : (0:ℝ) < N - 1 := by linarith
  have hzval : KK N q 2 = (N * yv N q ^ 2 - 1) / (N - 1) := by
    field_simp; linarith
  have target : 3 - 3 * yv N q + KK N q 2 = 1 + 2 * (q / N + 2 * (q * (q-1)) / (N * (N-1))) := by
    rw [hzval, hy]; field_simp; ring
  rw [target]
  have h1 : 2 * (q / N + 2 * (q * (q-1)) / (N * (N-1))) ≤ 2 * (C1 + C2) / C := by
    have a1 : (q:ℝ) / N + 2 * (q * (q-1)) / (N * (N-1)) =
        (q * (N + q - 2) + q * (q - 1)) / (N * (N - 1)) := by field_simp; ring
    rw [le_div_iff₀ hC, a1]
    have : (q * (N + q - 2) + q * (q - 1)) / (N * (N - 1)) * C ≤ C1 + C2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hA, hB]
    linarith
  have h2' : 2 * (C1 + C2) / C ≤ 2 * (∑ i ∈ range q, (N.choose i : ℝ)) / C := by
    apply div_le_div_of_nonneg_right _ hC.le; linarith
  linarith

/-! ### The envelope constant is `max(|K₂|, 1/(N-1))` -/

theorem K3_le_half (N l : ℕ) (hN : 32 ≤ N) (hl : 2*l ≤ N) :
    |KK N l 3| ≤ max |KK N l 2| (1 / ((N:ℝ) - 1)) := by
  have hN' : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hlN : l ≤ N := by omega
  have e2l := KK_two N l hlN (by omega)
  have e3l := KK_three N l hlN (by omega)
  set yl := yv N l
  have hyl0 : 0 ≤ yl := by
    simp only [yl, yv]
    have : ((2*l:ℕ):ℝ) ≤ N := by exact_mod_cast hl
    push_cast at this
    apply div_nonneg <;> linarith
  have hyl1 : yl ≤ 1 := by
    simp only [yl, yv]; rw [div_le_one (by linarith)]; have : (0:ℝ) ≤ l := by positivity
    linarith
  have hN1 : (0:ℝ) < (N:ℝ) - 1 := by linarith
  have hN2 : (0:ℝ) < (N:ℝ) - 2 := by linarith
  set k2 := KK N l 2
  set k3 := KK N l 3
  have e3' : ((N:ℝ) - 2) * k3 = yl * (N * k2 - 2) := by rw [e3l]; ring
  rcases le_or_gt 0 (N * k2 - 2) with hp | hp
  · have hk3 : 0 ≤ k3 := by
      have : 0 ≤ ((N:ℝ) - 2) * k3 := by rw [e3']; positivity
      nlinarith
    have hk2le1 : k2 ≤ 1 := by
      have : ((N:ℝ) - 1) * k2 ≤ ((N:ℝ) - 1) * 1 := by
        rw [e2l]
        have : yl^2 ≤ 1 := by nlinarith
        nlinarith
      exact le_of_mul_le_mul_left this hN1
    have : ((N:ℝ) - 2) * k3 ≤ ((N:ℝ) - 2) * k2 := by rw [e3']; nlinarith
    have := le_of_mul_le_mul_left this hN2
    rw [abs_of_nonneg hk3]
    exact (this.trans (le_abs_self _)).trans (le_max_left _ _)
  · have hP : ((N:ℝ) - 1) * (N * k2 - 2) = N^2 * yl^2 - 3*N + 2 := by
      have : ((N:ℝ) - 1) * (N * k2 - 2) = N * (((N:ℝ) - 1) * k2) - 2 * (N - 1) := by ring
      rw [this, e2l]; ring
    have hPn : (N:ℝ)^2 * yl^2 - 3*N + 2 < 0 := by rw [← hP]; exact mul_neg_of_pos_of_neg hN1 hp
    have hsq : (N:ℝ) * yl^2 ≤ 3 := by
      have hN0 : (0:ℝ) < N := by linarith
      have : (N:ℝ) * (N * yl^2) ≤ N * 3 := by nlinarith
      exact le_of_mul_le_mul_left this hN0
    have hval : ((N:ℝ) - 1) * ((N:ℝ) - 2) * k3 = yl * (N^2 * yl^2 - 3*N + 2) := by
      rw [mul_assoc, e3', ← hP]; ring
    have hneg : k3 ≤ 0 := by
      have : ((N:ℝ) - 2) * k3 ≤ 0 := by rw [e3']; exact mul_nonpos_of_nonneg_of_nonpos hyl0 hp.le
      by_contra hc; rw [not_le] at hc; have := mul_pos hN2 hc; linarith
    have hb : yl * (3*N - 2 - N^2 * yl^2) ≤ (N:ℝ) - 2 := by
      have h0 : (0:ℝ) ≤ N^2 * yl^2 := by positivity
      have h1 : 0 ≤ 3*N - 2 - N^2 * yl^2 := by linarith
      have h2 : 3*N - 2 - N^2 * yl^2 ≤ 3*(N:ℝ) := by linarith
      have h3 : (yl * (3*N - 2 - N^2 * yl^2))^2 ≤ ((N:ℝ) - 2)^2 := by
        have : (yl * (3*N - 2 - N^2 * yl^2))^2 ≤ yl^2 * (3*N)^2 := by
          rw [mul_pow]; gcongr
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 9*N)
        nlinarith
      have h4 : 0 ≤ yl * (3*N - 2 - N^2 * yl^2) := by positivity
      by_contra hc; rw [not_le] at hc
      nlinarith [mul_self_lt_mul_self (by linarith : (0:ℝ) ≤ N-2) hc]
    rw [abs_of_nonpos hneg]
    refine le_trans ?_ (le_max_right _ _)
    have : ((N:ℝ) - 1) * ((N:ℝ) - 2) * (-k3) ≤ ((N:ℝ) - 1) * ((N:ℝ) - 2) * (1/((N:ℝ)-1)) := by
      rw [show ((N:ℝ) - 1) * ((N:ℝ) - 2) * (1/((N:ℝ)-1)) = (N:ℝ) - 2 by field_simp]
      have e : ((N:ℝ)-1)*((N:ℝ)-2)*(-k3) = yl * (3*N - 2 - N^2*yl^2) := by
        linear_combination -hval
      rw [e]; exact hb
    exact le_of_mul_le_mul_left this (by positivity)

theorem Zv_eq (N q : ℕ) (hN : 32 ≤ N) (hq : q ≤ N) :
    Zv N q = max |KK N q 2| (1 / ((N:ℝ) - 1)) := by
  have h3 : |KK N q 3| ≤ max |KK N q 2| (1 / ((N:ℝ) - 1)) := by
    rcases le_or_gt (2*q) N with h | h
    · exact K3_le_half N q hN h
    · have := K3_le_half N (N-q) hN (by omega)
      rwa [KK_refl_q N q 3 (by omega) hq, KK_refl_q N q 2 (by omega) hq] at this
  simp only [Zv]
  apply le_antisymm
  · exact max_le (max_le (le_max_left _ _) h3) (le_max_right _ _)
  · exact max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

/-! ### Building a dual solution -/

/-- The multiplier of the sign row, from the `τ` column. -/
noncomputable def pT (α β ω : ℝ) : ℝ := max 0 ((16/3) * ((1 - β - 2*ω)/4 - (α - β)/2))

theorem build (n : ℕ) (x y z Z α β θ ω : ℝ) (hγ : 0 ≤ 1 - β - 2*ω) (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
    (c3 : y ≤ α - 3*ω) (c4 : z ≤ β + 4*ω) (cMo : Z ≤ α - ((n:ℝ) - 2)*ω) (cMe : Z ≤ β + 6*ω)
    (cO : cTo n y ≤ α + aTo n * θ - iTo n * ω) (cE : cTe n y ≤ β + aTe n * θ + iTe n * ω)
    (hm : 0 ≤ x - α - pT α β ω - (1 - β - 2*ω) + θ + ω)
    (hB : 4*(α - y) + (β - z) - 8*ω + 4*θ - 35/1000 * (1 - β - 2*ω) -
      1/50 * (x - α - pT α β ω - (1 - β - 2*ω) + θ + ω) ≤ 0) :
    Nonempty (UDual n x y z Z (35/1000) (398/100)) := by
  have hp0 : 0 ≤ pT α β ω := le_max_left _ _
  have hp1 : (16/3) * ((1 - β - 2*ω)/4 - (α - β)/2) ≤ pT α β ω := le_max_right _ _
  exact ⟨⟨α, β, pT α β ω, x - α - pT α β ω - (1 - β - 2*ω) + θ + ω, 1 - β - 2*ω, θ, ω, 0,
    hp0, hm, hγ, hθ, hω, le_rfl, by linarith, by linarith, by linarith, c3, c4, cMo, cMe, cO, cE,
    by linarith⟩⟩

/-! ### The cases -/

section
variable (n : ℕ) (x y z Z K : ℝ)

/-- `y < 0`: `α = β = max(Z, |y|)`, `ω = 0`. Here `a = -y ≥ 1/N` and `x ≥ 1 + 2Na`. -/
theorem case_neg (Nr : ℝ) (hn : (n:ℝ) = Nr + 2) (hN : 498 ≤ Nr) (hK : K * (Nr - 1) = 1)
    (hy : y < 0) (hNa : 1 ≤ Nr * (-y)) (hy1 : -1 ≤ y) (hx : 1 + 2 * Nr * (-y) ≤ x)
    (hzlo : -K ≤ z) (hzZ : z ≤ Z) (hZK : K ≤ Z) (hZ : Z ≤ max (-y) K) (hZ1 : Z ≤ 1) :
    Nonempty (UDual n x y z Z (35/1000) (398/100)) := by
  set a := -y with ha
  set M := max Z a
  have hM1 : M ≤ 1 := max_le hZ1 (by linarith)
  have hMa : a ≤ M := le_max_right _ _
  have hMZ : Z ≤ M := le_max_left _ _
  have hK00 : 0 < K := by nlinarith
  have hMb : M ≤ a + K := max_le (hZ.trans (max_le (by linarith) (by linarith))) (by linarith)
  have hn0 : (0:ℝ) < n := by rw [hn]; linarith
  have hθ : 0 ≤ (1 - M) / n := div_nonneg (by linarith) hn0.le
  have hnθ : (n:ℝ) * ((1 - M) / n) = 1 - M := by field_simp
  have hp : pT M M 0 = 4/3 * (1 - M) := by
    simp only [pT]; rw [max_eq_right (by nlinarith)]; ring
  have hK0 : 0 < K := by nlinarith
  have hK1 : K ≤ 1/497 := by
    have : K * 497 ≤ K * (Nr - 1) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    rw [hK] at this; rw [le_div_iff₀ (by norm_num)]; linarith
  have hθ1 : (1 - M) / n ≤ 1/500 := by
    rw [div_le_iff₀ hn0]
    have : (500:ℝ) ≤ n := by rw [hn]; linarith
    have : 0 ≤ M := le_trans (by linarith) hMZ
    nlinarith
  refine build n x y z Z M M ((1 - M)/n) 0 (by linarith) hθ le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · simp only [cTo, aTo, iTo]; split
    · rw [hnθ]; linarith
    · rw [abs_of_neg hy]; linarith
  · simp only [cTe, aTe, iTe]; split
    · rw [abs_of_neg hy]; linarith
    · rw [hnθ]; linarith
  · rw [hp]; nlinarith
  · rw [hp]
    -- the bound, using `Na ≥ 1` and `N ≥ 498`
    have hm : 2 * Nr * a - 4/3 ≤ x - M - 4/3 * (1 - M) - (1 - M - 2*0) + (1 - M)/n + 0 := by
      nlinarith
    have key : 4 * (M - y) + (M - z) - 8 * 0 + 4 * ((1 - M) / n) - 35/1000 * (1 - M - 2*0) -
        1/50 * (2 * Nr * a - 4/3) ≤ 0 := by
      have h1 : 4 * (M - y) + (M - z) ≤ 9 * a + 6 * K := by linarith
      have h2 : -(35/1000) * (1 - M) ≤ -(35/1000) + 35/1000 * (a + K) := by nlinarith
      -- a (N/25 - 9.035) ≥ (N/25 - 9.035)/N
      have h3 : a * (Nr/25 - 9035/1000) ≥ 1/25 - 9035/1000 / Nr := by
        have hN0 : 0 < Nr := by linarith
        have ha1 : 1/Nr ≤ a := by rw [div_le_iff₀ hN0]; linarith
        have := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ Nr/25 - 9035/1000 by linarith)
        have e : 1/Nr * (Nr/25 - 9035/1000) = 1/25 - 9035/1000/Nr := by field_simp
        linarith
      have h4 : 9035/1000 / Nr ≤ 9035/1000 / 498 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
      nlinarith
    linarith

end

section
variable (n : ℕ) (x y z Z K : ℝ)

/-- `y ≥ 0`, `n` even: `ω = 0`, `β = Z`, `α = max(y, Z)`. -/
theorem case_even (hn' : ¬ Odd n) (Nr : ℝ) (hn : (n:ℝ) = Nr + 2) (hN : 498 ≤ Nr)
    (hK : K * (Nr - 1) = 1) (hy0 : 0 ≤ y) (hx : 3 - 3*y + z ≤ x) (he : 0 ≤ 1 - 2*y + z)
    (hzy : z ≤ y) (hzlo : -K ≤ z) (hzZ : z ≤ Z) (hZK : K ≤ Z) (hZ1 : Z ≤ 1)
    (dich : Z = z ∨ (Z = K ∧ y < 7/100)) :
    Nonempty (UDual n x y z Z (35/1000) (398/100)) := by
  have hn0 : (0:ℝ) < n := by rw [hn]; linarith
  have hK0 : 0 < K := by nlinarith
  have hK1 : K ≤ 1/497 := by
    have : K * 497 ≤ K * (Nr - 1) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    rw [hK] at this; rw [le_div_iff₀ (by norm_num)]; linarith
  have hθ : 0 ≤ (1 - Z) / n := div_nonneg (by linarith) hn0.le
  have hnθ : (n:ℝ) * ((1 - Z) / n) = 1 - Z := by field_simp
  have hθ1 : (1 - Z) / n ≤ (1 - Z) / 500 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num); rw [hn]; linarith
  set α := max y Z
  have hαy : y ≤ α := le_max_left _ _
  have hαZ : Z ≤ α := le_max_right _ _
  have cO : cTo n y ≤ α + aTo n * ((1 - Z) / n) - iTo n * 0 := by
    simp only [cTo, aTo, iTo, if_neg hn', abs_of_nonneg hy0]; linarith
  have cE : cTe n y ≤ Z + aTe n * ((1 - Z) / n) + iTe n * 0 := by
    simp only [cTe, aTe, iTe, if_neg hn']; rw [hnθ]; linarith
  rcases le_or_gt Z y with hyZ | hyZ
  · have hα : α = y := max_eq_left hyZ
    have hp : pT α Z 0 = max 0 (4/3 * (1 + Z - 2*y)) := by
      simp only [pT, hα]; congr 1; ring
    have hm : 0 ≤ x - α - pT α Z 0 - (1 - Z - 2*0) + (1 - Z)/n + 0 := by
      rw [hp, hα]
      rcases le_total 0 (4/3 * (1 + Z - 2*y)) with h | h
      · rw [max_eq_right h]
        rcases dich with d | ⟨d1, d2⟩
        · linarith
        · linarith
      · rw [max_eq_left h]; linarith
    refine build n x y z Z α Z ((1 - Z)/n) 0 (by linarith) hθ le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith) cO cE hm ?_
    rw [hα] at hm ⊢
    rcases dich with d | ⟨d1, -⟩
    · linarith
    · linarith
  · -- `y < Z`, so `Z = K`
    have hZK' : Z = K := by
      rcases dich with d | ⟨d1, -⟩
      · exact absurd (d ▸ hzy) (not_le.mpr hyZ)
      · exact d1
    have hα : α = Z := max_eq_right hyZ.le
    have hp : pT α Z 0 = 4/3 * (1 - Z) := by
      simp only [pT, hα]; rw [max_eq_right (by linarith)]; ring
    have hm : 0 ≤ x - α - pT α Z 0 - (1 - Z - 2*0) + (1 - Z)/n + 0 := by
      rw [hp, hα]; linarith
    refine build n x y z Z α Z ((1 - Z)/n) 0 (by linarith) hθ le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith) cO cE hm ?_
    rw [hα] at hm ⊢
    linarith

end

section
variable (n : ℕ) (x y z Z K : ℝ)

/-- `y ≥ 0`, `n` odd: `ω = (y-z)/(n-5)`, `α = Z + (n-2)ω`; if `Z = z` then `β = z - 4ω`,
`θ = (1-z+2ω)/n`, else `β = max(z-4ω, Z-6ω)`, `θ = 1/n + ω`. -/
theorem case_odd (hn' : Odd n) (Nr : ℝ) (hn : (n:ℝ) = Nr + 2) (hN : 498 ≤ Nr)
    (hK : K * (Nr - 1) = 1) (hy0 : 0 ≤ y) (hx : 3 - 3*y + z ≤ x)
    (hyz : 2 * (y - z) ≤ (Nr - 3) * (1 - 2*y + z))
    (hzy : z ≤ y) (hzlo : -K ≤ z) (hzZ : z ≤ Z) (hZK : K ≤ Z) (hZ1 : Z ≤ 1)
    (dich : Z = z ∨ (Z = K ∧ y < 7/100)) :
    Nonempty (UDual n x y z Z (35/1000) (398/100)) := by
  have hn0 : (0:ℝ) < n := by rw [hn]; linarith
  have hK0 : 0 < K := by nlinarith
  have hK1 : K ≤ 1/497 := by
    have : K * 497 ≤ K * (Nr - 1) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    rw [hK] at this; rw [le_div_iff₀ (by norm_num)]; linarith
  have hN3 : (0:ℝ) < Nr - 3 := by linarith
  obtain ⟨ω, hωe, hω⟩ : ∃ ω : ℝ, ω * (Nr - 3) = y - z ∧ 0 ≤ ω :=
    ⟨(y - z) / (Nr - 3), div_mul_cancel₀ _ hN3.ne', div_nonneg (by linarith) hN3.le⟩
  have hNω : Nr * ω = y - z + 3 * ω := by linear_combination hωe
  have hnω : (n:ℝ) * ω = y - z + 5 * ω := by rw [hn]; linear_combination hωe
  have cO : ∀ α θ : ℝ, 1 ≤ α + n * θ - n * ω → cTo n y ≤ α + aTo n * θ - iTo n * ω := by
    intro α θ h; simp only [cTo, aTo, iTo, if_pos hn']; exact h
  have cE : ∀ β θ : ℝ, z - 4*ω ≤ β → cTe n y ≤ β + aTe n * θ + iTe n * ω := by
    intro β θ h; simp only [cTe, aTe, iTe, if_pos hn', abs_of_nonneg hy0]
    have : ((n:ℝ) - 1) * ω = y - z + 4 * ω := by rw [sub_mul, hnω]; ring
    rw [this]; linarith
  have cMo : ∀ Z' : ℝ, Z' ≤ (Z' + Nr * ω) - ((n:ℝ) - 2) * ω := by
    intro Z'; rw [hn]; ring_nf; rfl
  rcases dich with d | ⟨d1, d2⟩
  · subst d
    obtain ⟨θ, hnθ, hθ5⟩ : ∃ θ : ℝ, (n:ℝ) * θ = 1 - Z + 2*ω ∧ 500 * θ ≤ 1 - Z + 2*ω := by
      refine ⟨(1 - Z + 2*ω)/n, by field_simp, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ hn0]
      have : (500:ℝ) ≤ n := by rw [hn]; linarith
      nlinarith
    have hθ : 0 ≤ θ := by
      by_contra hc; rw [not_le] at hc
      have := mul_neg_of_pos_of_neg hn0 hc; linarith
    have hp : pT (Z + Nr*ω) (Z - 4*ω) ω = max 0 ((16/3) * ((1 - 2*y + Z)/4 - 3*ω)) := by
      simp only [pT]; rw [hNω]; congr 1; ring
    have hm : 0 ≤ x - (Z + Nr*ω) - pT (Z + Nr*ω) (Z - 4*ω) ω - (1 - (Z - 4*ω) - 2*ω) + θ + ω := by
      rw [hp, hNω]
      rcases le_total 0 ((16/3) * ((1 - 2*y + Z)/4 - 3*ω)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]
        have : 4 * ω ≤ 2 * (1 - 2*y + Z) := by
          have : 2 * ω * (Nr - 3) ≤ (Nr - 3) * (1 - 2*y + Z) := by linarith
          nlinarith
        linarith
    refine build n x y Z Z (Z + Nr*ω) (Z - 4*ω) θ ω (by linarith) hθ hω (by linarith)
      (by linarith) (cMo Z) (by linarith) (cO _ _ (by linarith)) (cE _ _ le_rfl) hm ?_
    rw [hNω] at hm ⊢
    linarith
  · subst d1
    have hω5 : ω * 495 ≤ 7/100 + Z := by
      have : ω * 495 ≤ ω * (Nr - 3) := mul_le_mul_of_nonneg_left (by linarith) hω
      linarith
    have hn5 : (n:ℝ) * (1/n) = 1 := by field_simp
    have hn500 : 1/(n:ℝ) ≤ 1/500 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); rw [hn]; linarith
    have hn1 : 0 ≤ 1/(n:ℝ) := by positivity
    set β := max (z - 4*ω) (Z - 6*ω) with hβd
    have hβ1 : z - 4*ω ≤ β := le_max_left _ _
    have hβ2 : Z - 6*ω ≤ β := le_max_right _ _
    have hβ3 : β ≤ Z - 2*ω := max_le (by linarith) (by linarith)
    have hp : pT (Z + Nr*ω) β ω ≤ 4/3 * (1 - β - 2*ω) := by
      simp only [pT]
      apply max_le (by linarith)
      have : 0 ≤ Z + Nr*ω - β := by rw [hNω]; linarith
      linarith
    have hp0 : 0 ≤ pT (Z + Nr*ω) β ω := le_max_left _ _
    have hm : 0 ≤ x - (Z + Nr*ω) - pT (Z + Nr*ω) β ω - (1 - β - 2*ω) + (1/n + ω) + ω := by
      linarith
    refine build n x y z Z (Z + Nr*ω) β (1/n + ω) ω (by linarith) (by linarith) hω
      (by linarith) (by linarith) (cMo Z) (by linarith)
      (cO _ _ (by rw [mul_add, hn5]; nlinarith)) (cE _ _ hβ1) hm ?_
    linarith

end

/-- **The closed form.** For `n = N+2 ≥ 500` and `3 ≤ t = q+1 ≤ n-4` the uniform program has a
dual solution at the gap `35/1000` and `w₁ ≤ 398/100`. -/
theorem tail_dual (N q : ℕ) (hN : 498 ≤ N) (hq1 : 2 ≤ q) (hq2 : q + 3 ≤ N) :
    Nonempty (UDual (N+2) (xv N q) (yv N q) (KK N q 2) (Zv N q) (35/1000) (398/100)) := by
  have hqN : q ≤ N := by omega
  have hNr : (498:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (0:ℝ) < (N:ℝ) - 1 := by linarith
  set K : ℝ := 1 / ((N:ℝ) - 1) with hKd
  have hK : K * ((N:ℝ) - 1) = 1 := by rw [hKd]; field_simp
  have hK0 : 0 < K := by positivity
  set y := yv N q with hyd
  set z := KK N q 2 with hzd
  set Z := Zv N q with hZd
  have hz : ((N:ℝ) - 1) * z = N * y^2 - 1 := KK_two N q hqN (by omega)
  have hyv : y * N = (N:ℝ) - 2*q := by rw [hyd]; simp only [yv]; field_simp
  have hq0 : (0:ℝ) ≤ q := by positivity
  have hqr : (q:ℝ) + 3 ≤ N := by exact_mod_cast hq2
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq1
  have hy1 : y ≤ 1 := by nlinarith
  have hy1' : -1 ≤ y := by nlinarith
  have hZe : Z = max |z| K := Zv_eq N q (by omega) hqN
  have hya : |y| ≤ 1 := abs_le.mpr ⟨hy1', hy1⟩
  have hzy : z ≤ |y| := by
    have : ((N:ℝ) - 1) * (z - |y|) ≤ 0 := by
      have e : ((N:ℝ) - 1) * (z - |y|) = (|y| - 1) * (N * |y| + 1) := by
        rw [mul_sub, hz, ← sq_abs y]; ring
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    nlinarith
  have hzlo : -K ≤ z := by
    have : -1 ≤ ((N:ℝ) - 1) * z := by rw [hz]; nlinarith
    have : ((N:ℝ) - 1) * (-K) = -1 := by rw [mul_neg, mul_comm, hK]
    nlinarith
  have hzZ : z ≤ Z := by rw [hZe]; exact (le_abs_self z).trans (le_max_left _ _)
  have hZK : K ≤ Z := by rw [hZe]; exact le_max_right _ _
  have hK1 : K ≤ 1/497 := by
    have : K * 497 ≤ K * ((N:ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    rw [hK] at this; rw [le_div_iff₀ (by norm_num)]; linarith
  have hZ1 : Z ≤ 1 := by
    rw [hZe]; apply max_le _ (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hZle : Z ≤ max |y| K := by
    rw [hZe]; apply max_le _ (le_max_right _ _)
    rw [abs_le]; constructor
    · linarith [le_max_right |y| K]
    · exact hzy.trans (le_max_left _ _)
  have dich : Z = z ∨ (Z = K ∧ |y| < 7/100) := by
    rcases le_or_gt K z with h | h
    · left; rw [hZe, abs_of_nonneg (by linarith), max_eq_left h]
    · right
      refine ⟨by rw [hZe]; apply max_eq_right; rw [abs_le]; constructor <;> linarith, ?_⟩
      have h1 : ((N:ℝ) - 1) * z < 1 := by
        have := mul_lt_mul_of_pos_left h hN1; rw [mul_comm _ K, hK] at this; exact this
      rw [hz] at h1
      have h2 : (N:ℝ) * |y|^2 < 2 := by rw [sq_abs]; linarith
      by_contra hc; rw [not_lt] at hc
      have := mul_le_mul hc hc (by norm_num) (abs_nonneg y)
      nlinarith
  have hy' : y = 1 - 2 * q / N := by
    have : y = y * N / N := by field_simp
    rw [this, hyv]; field_simp
  have hz' : z = (N * y^2 - 1) / ((N:ℝ) - 1) := by
    rw [eq_div_iff hN1.ne', mul_comm]; exact hz
  -- `N(N-1)(1 - 2y + z) = 4q(q-1)` and `(N-3)(1-2y+z) - 2(y-z) = 2(1-y)(q-2)`
  have he_id : (1 - 2*y + z) = 4 * q * (q - 1) / (N * ((N:ℝ) - 1)) := by
    rw [hz', hy']; field_simp; ring
  have hyz_id : ((N:ℝ) - 3) * (1 - 2*y + z) - 2 * (y - z) = 2 * (1 - y) * (q - 2) := by
    rw [hz', hy']; field_simp; ring
  have h1y : 0 ≤ 1 - y := by linarith
  have hyz : 2 * (y - z) ≤ ((N:ℝ) - 3) * (1 - 2*y + z) := by
    have : 0 ≤ 2 * (1 - y) * ((q:ℝ) - 2) := by
      apply mul_nonneg (by linarith) (by linarith)
    linarith
  have hn : (((N+2 : ℕ) : ℕ) : ℝ) = (N:ℝ) + 2 := by push_cast; ring
  rcases le_or_gt (2*q) N with h | h
  · -- `y ≥ 0`
    have hy0 : 0 ≤ y := by
      have : ((2*q:ℕ):ℝ) ≤ N := by exact_mod_cast h
      push_cast at this; nlinarith
    rw [abs_of_nonneg hy0] at hzy dich
    have hx := x_pascal N q hq1 (by omega)
    rcases Nat.even_or_odd N with hE | hO
    · have hn' : ¬ Odd (N+2) := by rw [Nat.not_odd_iff_even]; exact hE.add (by decide)
      exact case_even (N+2) _ y z Z K hn' N hn hNr hK hy0 hx (by rw [he_id]; apply div_nonneg (by nlinarith) (by positivity)) hzy hzlo hzZ hZK hZ1 dich
    · have hn' : Odd (N+2) := hO.add_even (by decide)
      exact case_odd (N+2) _ y z Z K hn' N hn hNr hK hy0 hx hyz hzy hzlo hzZ hZK hZ1 dich
  · -- `y < 0`
    have hNa : 1 ≤ (N:ℝ) * (-y) := by
      have : ((N + 1 : ℕ):ℝ) ≤ ((2*q : ℕ):ℝ) := by exact_mod_cast h
      push_cast at this
      have e : (N:ℝ) * (-y) = 2*q - N := by linarith [mul_comm (N:ℝ) y, mul_neg (N:ℝ) y]
      rw [e]; linarith
    have hy : y < 0 := by
      have := (pos_of_mul_pos_right (by linarith : (0:ℝ) < (N:ℝ) * (-y)) hN0.le)
      linarith
    have hx := x_lin N q hqN h
    rw [abs_of_neg hy] at hZle
    exact case_neg (N+2) _ y z Z K N hn hNr hK hy hNa hy1' (by linarith [mul_comm (N:ℝ) y, mul_neg (N:ℝ) y]) hzlo hzZ hZK hZle hZ1

end FangHuang
