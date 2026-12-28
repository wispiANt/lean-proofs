module

public import FixedProof.LargeT.Caps

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j : ℕ} {ρ a b w : ℝ}

/-- balancing the caps -/
theorem balance {n d m q : ℕ} (hm : m ≤ n) {K : Fin r → ℕ} (hg : (0:ℝ) < (ball n d m q).card) {l : ℝ}
    (hl : ((ball n d m (q+1)).card : ℝ) ≤ l * (ball n d m q).card) {s : ℕ} (hK : ∑ i, K i = r * q + s) :
    ∏ i, ((ball n d m (K i)).card : ℝ) ≤ ((ball n d m q).card : ℝ) ^ r * l ^ s := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (ball n d m (q+1)).card / (ball n d m q).card := ⟨_, rfl⟩
  have hx1 : ((ball n d m (q+1)).card : ℝ) = x * (ball n d m q).card := by rw [hx, div_mul_cancel₀ _ hg.ne']
  have hmono : ∀ j, ((ball n d m j).card : ℝ) ≤ (ball n d m (j+1)).card := fun j => by
    exact_mod_cast ball_mono n d m (Nat.le_succ j)
  have x0 : 0 < x := by rw [hx]; exact div_pos (lt_of_lt_of_le hg (hmono q)) hg
  have hxl : x ≤ l := by rw [hx, div_le_iff₀ hg]; exact hl
  have h := fun i => tangent (g := fun j => ((ball n d m j).card : ℝ)) (fun _ => Nat.cast_nonneg _) hmono
    (fun j => by exact_mod_cast ball_lc hm j) hg hx1 (K i)
  have h2 : ∏ i, (((ball n d m (K i)).card : ℝ) * x ^ q) ≤ ∏ i, (((ball n d m q).card : ℝ) * x ^ K i) :=
    prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)) fun i _ => h i
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow_eq_pow_sum, hK, card_univ, Fintype.card_fin,
    pow_add, ← pow_mul, mul_comm q r] at h2
  have h3 : ∏ i, ((ball n d m (K i)).card : ℝ) ≤ ((ball n d m q).card : ℝ) ^ r * x ^ s := by
    refine le_of_mul_le_mul_right ?_ (show 0 < x ^ (r * q) by positivity)
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le hxl _) (pow_nonneg (Nat.cast_nonneg _) _))

/-- **Proposition 14** -/
theorem equal_caps (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ Sm fun ε => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∃ K : ℕ, t + r * K ≤ n ∧
      (1 - C * ε) * (Om r n t d : ℝ) ≤ ((ball n d (t + r * K) K).card : ℝ) ^ r := by
  obtain ⟨C₁, p1, h1⟩ := caps r hr hc
  obtain ⟨C₂, p2, h2⟩ := ball_cor r hc
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₁ + r + 1 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  refine ⟨C₁ + (r + r * r) * (C₂ * B), by positivity, ?_⟩
  refine ((Sm.pos.and h1).and ((h2.scale B0).and (Sm.lin C₁ (show (0:ℝ) < 1 by norm_num)))).imp ?_
  rintro ε ⟨⟨hε, T₁, h1⟩, ⟨T₂, h2⟩, e1⟩
  obtain ⟨T₃, h3⟩ := Om_pos r hc
  refine ⟨T₁ + T₂ + T₃ + ⌈1 / ε⌉₊, fun n t d ρ a b w P ht => ?_⟩
  have O0 := h3 n t d ρ a b w P (by omega)
  have hεt : 1 ≤ ε * t := ceil_mul hε (by omega)
  obtain ⟨D, hD, hDO⟩ := Om_attained (r := r) (n := n) (t := t) (d := d) (by omega)
  have hDO : ∏ i, ((D i).card : ℝ) = Om r n t d := by exact_mod_cast hDO
  obtain ⟨m, K, hmn, hm, hK, hsum, hP, -⟩ := h1 n t d ρ a b w P (by omega) D hD (by rw [hDO]; nlinarith)
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ i, K i) / r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (∑ i, K i) % r := ⟨_, rfl⟩
  have hdiv : ∑ i, K i = r * q + s := by rw [hq, hs]; exact (Nat.div_add_mod _ _).symm
  have hsr : s < r := by rw [hs]; exact Nat.mod_lt _ (by omega)
  have hsr' : (s:ℝ) ≤ r := by exact_mod_cast hsr.le
  have hqa : |(q:ℝ) - a * w| ≤ B * ε * t := by
    have e1 : |∑ i, ((K i : ℝ) - a * w)| ≤ r * (C₁ * ε * t) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hK i).trans (le_of_eq ?_)); simp
    have e2 : ∑ i, ((K i : ℝ) - a * w) = r * q + s - r * (a * w) := by
      rw [sum_sub_distrib]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((∑ i, K i : ℕ) : ℝ) = r * q + s := by exact_mod_cast hdiv
      push_cast at this; rw [this]
    rw [e2] at e1
    obtain ⟨e3, e4⟩ := abs_le.mp e1
    have e5 : (r:ℝ) * 1 ≤ r * (ε * t) := by gcongr
    have e6 : 0 ≤ r * (r * (ε * t)) := by positivity
    have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
    rw [abs_le, hB]
    constructor <;> refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < r by linarith) <;> linarith
  have hmi : ∀ i ≤ s, |((m - i : ℕ) : ℝ) - w| ≤ B * ε * t := fun i hi => by
    rw [Nat.cast_sub (by omega)]
    have : (i:ℝ) ≤ r := by exact_mod_cast hi.trans hsr.le
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have e5 : (r:ℝ) * 1 ≤ r * (ε * t) := by gcongr
    obtain ⟨e3, e4⟩ := abs_le.mp hm
    rw [abs_le, hB]; constructor <;> linarith
  obtain ⟨x, hx⟩ : ∃ x, x = C₂ * (B * ε) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have cor := fun i (hi : i ≤ s) => h2 n t d ρ a b w P (by omega) (m - i) q (hmi i hi) hqa
  rw [← hx] at cor
  obtain ⟨-, -, G0, -, -, hl, -⟩ := cor 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at G0 hl
  have ρ0 : 0 < ρ := by linarith [P.rho1]
  have hbal := balance (K := K) hmn G0 hl hdiv
  have hstep : ∀ i ≤ s, ρ ^ i * ((ball n d m q).card : ℝ) ≤ (1 + x) ^ i * (ball n d (m - i) q).card := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h4 := (cor (i+1) hi).2.2.2.2.2.2
      rw [show m - (i+1) + 1 = m - i by omega] at h4
      calc _ = ρ * (ρ ^ i * ((ball n d m q).card : ℝ)) := by ring
        _ ≤ ρ * ((1 + x) ^ i * (ball n d (m - i) q).card) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) ρ0.le
        _ = (1 + x) ^ i * (ρ * (ball n d (m - i) q).card) := by ring
        _ ≤ (1 + x) ^ i * ((1 + x) * (ball n d (m - (i+1)) q).card) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
  have hms : m - s = t + r * q := by omega
  have hfin := hstep s le_rfl
  rw [hms] at hfin
  refine ⟨q, by omega, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (ball n d (t + r * q) q).card := ⟨_, rfl⟩
  rw [← hg] at hfin ⊢
  have g0 : 0 ≤ g := by rw [hg]; exact Nat.cast_nonneg _
  have h5 : ∏ i, ((ball n d m (K i)).card : ℝ) ≤ (1 + x) ^ (r + r * r) * g ^ r := by
    calc _ ≤ _ := hbal
      _ = (1 + x) ^ s * (ρ ^ s * ((ball n d m q).card : ℝ)) ^ r := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r s]; ring
      _ ≤ (1 + x) ^ s * ((1 + x) ^ s * g) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) G0.le) hfin _) (by positivity)
      _ = (1 + x) ^ (s + s * r) * g ^ r := by rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ?_) (by positivity)
          have := Nat.mul_le_mul_right r hsr.le; omega
  have h6 : (1 + x) ^ (r + r * r) ≤ Real.exp ((r + r * r) * x) := by
    have := Real.add_one_le_exp x
    calc _ ≤ Real.exp x ^ (r + r * r) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  obtain ⟨y, hy⟩ : ∃ y, y = (r + r * r) * x := ⟨_, rfl⟩
  rw [← hy] at h6
  have h7 := Real.add_one_le_exp (-y)
  have h8 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have h9 : (1 - C₁ * ε) * (Om r n t d : ℝ) ≤ Real.exp y * g ^ r := hP.trans (h5.trans (by gcongr))
  calc (1 - (C₁ + (r + r * r) * (C₂ * B)) * ε) * (Om r n t d : ℝ) ≤ (1 - y) * ((1 - C₁ * ε) * Om r n t d) := by
        have e : (r + r * r) * (C₂ * B) * ε = y := by rw [hy, hx]; ring
        have : 0 ≤ y * (C₁ * ε) * (Om r n t d : ℝ) := by positivity
        have : (1 - (C₁ + (r + r * r) * (C₂ * B)) * ε) * (Om r n t d : ℝ) = (1 - C₁ * ε - y) * Om r n t d := by
          rw [← e]; ring
        rw [this]; linarith
    _ ≤ Real.exp (-y) * ((1 - C₁ * ε) * Om r n t d) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) O0.le)
    _ ≤ Real.exp (-y) * (Real.exp y * g ^ r) := by gcongr
    _ = g ^ r := by rw [← mul_assoc, h8, one_mul]

end LargeT
