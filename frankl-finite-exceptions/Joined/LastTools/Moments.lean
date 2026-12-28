module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Joined.LastTools.Defs
public import Joined.LastTools.Slice

@[expose] public section

universe u v w

/-!
# Linear statistics of a uniform `k`-subset: variance, exponential moments, moments, tails (Lemma 17 (b))

`c` is centred on `M`. The exponential moment comes from Maclaurin's inequality (Lemma 27 (d)), so no lower bound for
`1 - k/|M|` is needed.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type u} [decAlpha : DecidableEq α] {M : Finset α}

/-- The probability that `x ∈ X`. -/
lemma smean_mem {k : ℕ} (hk : k ≤ M.card) {x : α} (hx : x ∈ M) :
    smean M k (fun X => if x ∈ X then 1 else 0) = (k : ℝ) / M.card := by
  have h1 : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
  rcases k with _ | k
  · simp [smean]
  rw [smean_eq_wmean]
  have := wincl_singleton (w := fun _ => (1 : ℝ)) hx k
  simp only [wincl, singleton_subset_iff] at this
  rw [this, one_mul]
  simp only [es, prod_const_one, sum_const, card_powersetCard, nsmul_eq_mul, mul_one,
    card_erase_of_mem hx]
  have h2 : M.card = (M.card - 1) + 1 := by have := card_pos.2 ⟨x, hx⟩; omega
  have h3 : (M.card : ℝ) * (M.card - 1).choose k = M.card.choose (k + 1) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (M.card - 1) k
    rw [← h2] at this; exact_mod_cast this
  have h4 : (0 : ℝ) < M.card.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  rw [div_eq_div_iff h4.ne' h1.ne']
  push_cast; linarith

/-- The mean of a linear statistic. -/
theorem smean_linear {k : ℕ} (hk : k ≤ M.card) (c : α → ℝ) :
    smean M k (fun X => ∑ x ∈ X, c x) = (k : ℝ) / M.card * ∑ x ∈ M, c x := by
  have : smean M k (fun X => ∑ x ∈ X, c x) =
      smean M k (fun X => ∑ x ∈ M, c x * if x ∈ X then 1 else 0) := by
    refine smean_congr fun X hX _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, inter_eq_right.2 hX]
  rw [this, smean_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [smean_mul_left, smean_mem hk hx, mul_comm]

/-- The probability that `x, y ∈ X`. -/
lemma smean_mem_mem {k : ℕ} (hk : k ≤ M.card) {x y : α} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    smean M k (fun X => (if x ∈ X then 1 else 0) * (if y ∈ X then 1 else 0)) =
      (k : ℝ) * (k - 1) / (M.card * (M.card - 1)) := by
  rcases k with _ | k
  · simp [smean]
  have hy' : y ∈ M.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  have hc : (M.erase x).card = M.card - 1 := card_erase_of_mem hx
  have hw : ∀ (N : Finset α) (i : ℕ) (J : Finset α), wincl N (fun _ => (1 : ℝ)) i J =
      smean N i (fun X => if J ⊆ X then 1 else 0) := fun N i J => by rw [wincl, smean_eq_wmean]
  have h := wincl_insert (M := M) (w := fun _ => (1 : ℝ)) (fun _ _ => one_pos) hx
    (J := {y}) (by simpa using hxy) hk
  rw [hw, hw, hw] at h
  simp only [singleton_subset_iff] at h
  rw [smean_mem hk hx, smean_mem (by omega) hy', hc] at h
  have h1 : smean M (k + 1) (fun X => (if x ∈ X then (1 : ℝ) else 0) * (if y ∈ X then 1 else 0)) =
      smean M (k + 1) (fun X => if insert x {y} ⊆ X then 1 else 0) := by
    refine smean_congr fun X _ _ => ?_
    by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ X <;> simp [h1, h2, insert_subset_iff]
  rw [h1, h, div_mul_div_comm, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]
  push_cast; ring

/-- **Lemma 17 (b)**, covariance of two linear statistics, one of them centred. -/
theorem smean_mul {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) (e : α → ℝ) :
    smean M k (fun X => (∑ x ∈ X, c x) * ∑ x ∈ X, e x) =
      (k : ℝ) * (M.card - k) / (M.card * (M.card - 1)) * ∑ x ∈ M, c x * e x := by
  have h1 : smean M k (fun X => (∑ x ∈ X, c x) * ∑ x ∈ X, e x) =
      smean M k (fun X => ∑ x ∈ M, ∑ y ∈ M,
        (c x * e y) * ((if x ∈ X then 1 else 0) * if y ∈ X then 1 else 0)) := by
    refine smean_congr fun X hX _ => ?_
    have h : ∀ f : α → ℝ, ∑ x ∈ X, f x = ∑ x ∈ M, f x * if x ∈ X then 1 else 0 := by
      intro f
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, inter_eq_right.2 hX]
    rw [h c, h e, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rcases M.eq_empty_or_nonempty with rfl | hM
  · have : k = 0 := by simpa using hk
    subst this; simp [smean]
  have hN : (1 : ℝ) ≤ M.card := by exact_mod_cast card_pos.2 hM
  rw [h1, smean_sum]
  set P1 : ℝ := (k : ℝ) / M.card
  set P2 : ℝ := (k : ℝ) * (k - 1) / (M.card * (M.card - 1))
  have h2 : ∀ x ∈ M, smean M k (fun X => ∑ y ∈ M,
      (c x * e y) * ((if x ∈ X then 1 else 0) * if y ∈ X then 1 else 0)) =
      c x * (P2 * ∑ y ∈ M, e y) + (P1 - P2) * (c x * e x) := by
    intro x hx
    rw [smean_sum]
    have h3 : ∀ y ∈ M, smean M k (fun X =>
        (c x * e y) * ((if x ∈ X then 1 else 0) * if y ∈ X then 1 else 0)) =
        c x * P2 * e y + if x = y then (P1 - P2) * (c x * e y) else 0 := by
      intro y hy
      rw [smean_mul_left]
      by_cases hxy : x = y
      · subst hxy
        have : smean M k (fun X => (if x ∈ X then (1 : ℝ) else 0) * if x ∈ X then 1 else 0) = P1 := by
          refine Eq.trans ?_ (smean_mem hk hx)
          exact smean_congr fun X _ _ => by split_ifs <;> norm_num
        rw [this]; simp only [ite_true]; ring
      · rw [smean_mem_mem hk hx hy hxy]; simp only [hxy, ite_false]; ring
    rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hx]
    ring
  rw [sum_congr rfl h2, sum_add_distrib, ← sum_mul, hc, zero_mul, zero_add, ← mul_sum]
  rcases hN.eq_or_lt with h | h
  · -- one label: `c = 0`
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by exact_mod_cast h.symm : M.card = 1)
    rw [sum_singleton] at hc
    simp [hc]
  · congr 1
    have : (M.card : ℝ) - 1 ≠ 0 := by linarith
    simp only [P1, P2]
    field_simp
    ring


/-- **Lemma 17 (b)**, variance. -/
theorem smean_sq {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => (∑ x ∈ X, c x) ^ 2) =
      (k : ℝ) * (M.card - k) / (M.card * (M.card - 1)) * ∑ x ∈ M, c x ^ 2 := by
  simp only [sq]; exact smean_mul hk hc c

lemma exp_le_quad (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have h1 : Complex.exp x - ∑ m ∈ range 2, (x : ℂ) ^ m / m.factorial =
      ((Real.exp x - (1 + x) : ℝ) : ℂ) := by simp [sum_range_succ]
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [le_abs_self (Real.exp x - (1 + x))]

/-- **Lemma 17 (b)**, exponential moment. `L` bounds `|c|`. -/
theorem smean_exp_linear {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {L : ℝ}
    (hL : ∀ x ∈ M, |c x| ≤ L) (l : ℝ) :
    smean M k (fun X => Real.exp (l * ∑ x ∈ X, c x)) ≤
      Real.exp (l ^ 2 * ((k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2) * Real.exp (|l| * L)) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · have : k = 0 := by simpa using hk
    subst this; simp [smean]
  have hN : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hM
  have hC : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have h1 := es_le_choose (M := M) (w := fun x => Real.exp (l * c x))
    (fun _ _ => (Real.exp_pos _).le) k
  have h2 : smean M k (fun X => Real.exp (l * ∑ x ∈ X, c x)) =
      es M (fun x => Real.exp (l * c x)) k / M.card.choose k := by
    rw [smean_eq, es]
    congr 1
    exact sum_congr rfl fun X _ => by rw [mul_sum, Real.exp_sum]
  rw [h2, div_le_iff₀ hC]
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hC.le
  set v := l ^ 2 * Real.exp (|l| * L) * ∑ x ∈ M, c x ^ 2 with hv
  have h3 : (∑ x ∈ M, Real.exp (l * c x)) / M.card ≤ Real.exp (v / M.card) := by
    have h4 : ∑ x ∈ M, Real.exp (l * c x) ≤ M.card + v := by
      calc _ ≤ ∑ x ∈ M, (1 + l * c x + l ^ 2 * Real.exp (|l| * L) * c x ^ 2) := by
            refine sum_le_sum fun x hx => (exp_le_quad _).trans ?_
            have : Real.exp |l * c x| ≤ Real.exp (|l| * L) := by
              rw [abs_mul]
              exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hL x hx) (abs_nonneg l))
            have := mul_le_mul_of_nonneg_left this (sq_nonneg (l * c x))
            linarith [this, mul_pow l (c x) 2,
              (by ring : (l * c x) ^ 2 * Real.exp (|l| * L) = l ^ 2 * Real.exp (|l| * L) * c x ^ 2)]
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hc, ← mul_sum]; simp [hv]
    rw [div_le_iff₀ hN]
    refine h4.trans ?_
    have := Real.add_one_le_exp (v / M.card)
    calc (M.card : ℝ) + v = (v / M.card + 1) * M.card := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hN.le
  calc _ ≤ Real.exp (v / M.card) ^ k :=
        pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) hN.le) h3 k
    _ = _ := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hv]; ring

lemma momC_pos (s : ℝ) : 0 < momC s := by unfold momC; positivity

lemma cosh_ge_pow {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    u ^ (2 * m) ≤ ((2 * m).factorial : ℝ) * (Real.cosh u - 1) := by
  have h := Real.hasSum_cosh u
  have h0 : ∀ n : ℕ, 0 ≤ u ^ (2 * n) / ((2 * n).factorial : ℝ) := fun n => by
    rw [pow_mul]; positivity
  have h1 := sum_le_hasSum {0, m} (fun n _ => h0 n) h
  rw [sum_pair (by omega)] at h1
  have hf : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
  have h2 : u ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.cosh u - 1 := by
    simp at h1; linarith
  rwa [div_le_iff₀' hf] at h2

lemma rpow_le_cosh {s : ℝ} (hs : 2 ≤ s) (u : ℝ) :
    |u| ^ s ≤ (2 + ((2 * ⌈s⌉₊).factorial : ℝ)) * (Real.cosh u - 1) := by
  have h2 := cosh_ge_pow (le_refl 1) u
  have hm : 1 ≤ ⌈s⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h3 := cosh_ge_pow hm u
  have hm' : s ≤ ⌈s⌉₊ := Nat.le_ceil s
  have h4 : |u| ^ s ≤ u ^ 2 + u ^ (2 * ⌈s⌉₊) := by
    have e1 : 0 ≤ u ^ (2 * ⌈s⌉₊) := by rw [pow_mul]; positivity
    rcases le_total |u| 1 with h | h
    · have : |u| ^ s ≤ |u| ^ (2 : ℝ) := by
        rcases (abs_nonneg u).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge h0 h hs
      rw [Real.rpow_two, sq_abs] at this
      linarith
    · have : |u| ^ s ≤ |u| ^ ((2 * ⌈s⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith)
      rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul] at this
      linarith [sq_nonneg u]
  norm_num [Nat.factorial] at h2
  nlinarith

/-- **Lemma 17 (b)**, moments, for real `s ≥ 2`. Here `V = (k/|M|) ‖c‖²` and `L` bounds `|c|`. -/
theorem smean_abs_rpow {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ M, |c x| ≤ L) {s : ℝ} (hs : 2 ≤ s) :
    smean M k (fun X => |∑ x ∈ X, c x| ^ s) ≤
      momC s * (√((k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2) ^ s +
        (k : ℝ) / M.card * (∑ x ∈ M, c x ^ 2) * L ^ (s - 2)) := by
  set V : ℝ := (k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2 with hV
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  set T : ℝ := max (√V) L with hT
  have hT0 : 0 ≤ T := hL0.trans (le_max_right _ _)
  rcases hT0.eq_or_lt with h | h
  · have hL' : L = 0 := le_antisymm (h ▸ le_max_right _ _) hL0
    have : smean M k (fun X => |∑ x ∈ X, c x| ^ s) = smean M k (fun _ => 0) := by
      refine smean_congr fun X hX _ => ?_
      rw [sum_eq_zero fun x hx => abs_eq_zero.1 (le_antisymm (hL' ▸ hL x (hX hx)) (abs_nonneg _)),
        abs_zero, Real.zero_rpow (by linarith)]
    rw [this, smean_const hk]
    exact mul_nonneg (momC_pos s).le (add_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg V) s)
      (mul_nonneg hV0 (Real.rpow_nonneg hL0 (s - 2))))
  set A : ℝ := 2 + ((2 * ⌈s⌉₊).factorial : ℝ) with hA
  have hA0 : 0 < A := by positivity
  have hVT : V ≤ T ^ 2 := by
    rw [← Real.sq_sqrt hV0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  set y : ℝ := V / T ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := div_le_one_of_le₀ hVT (by positivity)
  -- exponential moments at `±1/T`
  have hexp : ∀ l : ℝ, |l| = 1 / T →
      smean M k (fun X => Real.exp (l * ∑ x ∈ X, c x)) ≤ 1 + y * Real.exp 4 := by
    intro l hl
    refine (smean_exp_linear hk hc hL l).trans ?_
    have h1 : l ^ 2 * V = y := by rw [← sq_abs, hl, hy]; field_simp
    have h2 : Real.exp (|l| * L) ≤ Real.exp 1 := Real.exp_le_exp.2 (by
      rw [hl, div_mul_eq_mul_div, one_mul]; exact div_le_one_of_le₀ (le_max_right _ _) hT0)
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [← hV, h1]
    have h4 : Real.exp (y * Real.exp (|l| * L)) ≤ Real.exp (y * Real.exp 1) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hy0)
    refine h4.trans ?_
    -- `exp x ≤ 1 + x exp x`
    have h5 : ∀ x : ℝ, Real.exp x ≤ 1 + x * Real.exp x := by
      intro x
      have := Real.add_one_le_exp (-x)
      have h6 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x]
    refine (h5 _).trans ?_
    have h7 : Real.exp (y * Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.2 (by nlinarith)
    have h8 : Real.exp 1 * Real.exp 3 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ y * Real.exp 1)
    nlinarith
  have hcosh : smean M k (fun X => Real.cosh ((∑ x ∈ X, c x) / T) - 1) ≤ y * Real.exp 4 := by
    have h1 := hexp (1 / T) (abs_of_pos (by positivity))
    have h2 := hexp (-(1 / T)) (by rw [abs_neg]; exact abs_of_pos (by positivity))
    have h3 : smean M k (fun X => Real.cosh ((∑ x ∈ X, c x) / T) - 1) =
        (1 / 2) * (smean M k (fun X => Real.exp (1 / T * ∑ x ∈ X, c x)) +
          smean M k (fun X => Real.exp (-(1 / T) * ∑ x ∈ X, c x))) - smean M k (fun _ => 1) := by
      rw [← smean_add, ← smean_mul_left, ← smean_sub]
      refine smean_congr fun X _ _ => ?_
      rw [Real.cosh_eq]
      have e1 : (∑ x ∈ X, c x) / T = 1 / T * ∑ x ∈ X, c x := by ring
      have e2 : -((∑ x ∈ X, c x) / T) = -(1 / T) * ∑ x ∈ X, c x := by ring
      rw [e2, e1]; ring
    rw [h3, smean_const hk]; linarith
  have hmain : smean M k (fun X => |∑ x ∈ X, c x| ^ s) ≤ T ^ s * (A * (y * Real.exp 4)) := by
    calc _ ≤ smean M k (fun X => (T ^ s * A) * (Real.cosh ((∑ x ∈ X, c x) / T) - 1)) := by
          refine smean_mono fun X _ _ => ?_
          have h1 := rpow_le_cosh hs ((∑ x ∈ X, c x) / T)
          rw [abs_div, abs_of_pos h, Real.div_rpow (abs_nonneg _) hT0,
            div_le_iff₀ (Real.rpow_pos_of_pos h s)] at h1
          linarith
      _ ≤ _ := by
          rw [smean_mul_left, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcosh hA0.le)
            (Real.rpow_nonneg hT0 s)
  refine hmain.trans ?_
  have hTs : T ^ s * y = V * T ^ (s - 2) := by
    rw [hy, Real.rpow_sub h, Real.rpow_two]; field_simp
  have hmax : V * T ^ (s - 2) ≤ √V ^ s + V * L ^ (s - 2) := by
    rcases le_total (√V) L with h1 | h1
    · rw [hT, max_eq_right h1]; linarith [Real.rpow_nonneg (Real.sqrt_nonneg V) s]
    · rw [hT, max_eq_left h1]
      have h2 : 0 < √V := by rw [hT, max_eq_left h1] at h; exact h
      have : V * √V ^ (s - 2) = √V ^ s := by
        rw [Real.rpow_sub h2, Real.rpow_two, Real.sq_sqrt hV0]
        field_simp [(Real.sqrt_pos.1 h2).ne']
      rw [this]; have := mul_nonneg hV0 (Real.rpow_nonneg hL0 (s - 2)); linarith
  calc _ = A * Real.exp 4 * (T ^ s * y) := by ring
    _ ≤ A * Real.exp 4 * (√V ^ s + V * L ^ (s - 2)) := by
        rw [hTs]; exact mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = _ := by rw [momC]

/-- **Lemma 17 (b)**, `E|c(X)|^s ≤ C_s ‖c‖^s`. -/
theorem smean_abs_rpow_le_norm {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    {s : ℝ} (hs : 2 ≤ s) :
    smean M k (fun X => |∑ x ∈ X, c x| ^ s) ≤ 2 * momC s * √(∑ x ∈ M, c x ^ 2) ^ s := by
  set W : ℝ := ∑ x ∈ M, c x ^ 2 with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hL : ∀ x ∈ M, |c x| ≤ √W := fun x hx =>
    Real.abs_le_sqrt (single_le_sum (f := fun x => c x ^ 2) (fun _ _ => sq_nonneg _) hx)
  refine (smean_abs_rpow hk hc (Real.sqrt_nonneg W) hL hs).trans ?_
  rw [← hW]
  have hq : (k : ℝ) / M.card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have hq0 : (0 : ℝ) ≤ (k : ℝ) / M.card := by positivity
  have h1 : √((k : ℝ) / M.card * W) ^ s ≤ √W ^ s :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith)) (by linarith)
  have h2 : (k : ℝ) / M.card * W * √W ^ (s - 2) ≤ √W ^ s := by
    rcases hW0.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_mul]; exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · have h3 : W * √W ^ (s - 2) = √W ^ s := by
        rw [Real.rpow_sub (Real.sqrt_pos.2 h), Real.rpow_two, Real.sq_sqrt hW0]; field_simp
      rw [mul_assoc, h3]
      have := Real.rpow_nonneg (Real.sqrt_nonneg W) s
      nlinarith
  have := momC_pos s
  nlinarith

/-- **Lemma 17 (b)**, tail bound. -/
theorem sprob_abs_linear {k : ℕ} (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ M, |c x| ≤ L) {y : ℝ} (hy : 0 ≤ y) :
    sprob M k (fun X => y ≤ |∑ x ∈ X, c x|) ≤
      2 * Real.exp (-(1 / 12 * min (y ^ 2 / ((k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2)) (y / L))) := by
  set V : ℝ := (k : ℝ) / M.card * ∑ x ∈ M, c x ^ 2 with hV
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have triv : min (y ^ 2 / V) (y / L) ≤ 0 → sprob M k (fun X => y ≤ |∑ x ∈ X, c x|) ≤
      2 * Real.exp (-(1 / 12 * min (y ^ 2 / V) (y / L))) := by
    intro h
    have : 1 ≤ Real.exp (-(1 / 12 * min (y ^ 2 / V) (y / L))) := Real.one_le_exp (by linarith)
    linarith [sprob_le_one hk (fun X => y ≤ |∑ x ∈ X, c x|)]
  rcases hL0.eq_or_lt with h | hLp
  · exact triv ((min_le_right _ _).trans (by rw [← h, div_zero]))
  rcases hV0.eq_or_lt with h | hVp
  · exact triv ((min_le_left _ _).trans (by rw [← h, div_zero]))
  set l : ℝ := min (y / (6 * V)) (1 / L) with hl
  have hl0 : 0 ≤ l := le_min (by positivity) (by positivity)
  have h1 : l * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (y / (6 * V)) (1 / L)) hL0
    rwa [one_div_mul_cancel hLp.ne'] at this
  have h2 : l * V ≤ y / 6 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (y / (6 * V)) (1 / L)) hV0
    refine this.trans_eq ?_
    field_simp
  have h3 : Real.exp (l * L) ≤ 3 :=
    (Real.exp_le_exp.2 h1).trans Real.exp_one_lt_three.le
  have h4 : 1 / 12 * min (y ^ 2 / V) (y / L) ≤ l * y / 2 := by
    rw [hl]
    rcases min_choice (y / (6 * V)) (1 / L) with h | h <;> rw [h]
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq ?_
      field_simp; ring
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
      have : 0 ≤ y / L := by positivity
      have e : 1 / L * y / 2 = 1 / 2 * (y / L) := by ring
      rw [e]; linarith
  have key : ∀ l' : ℝ, |l'| = l →
      sprob M k (fun X => l * y ≤ l' * ∑ x ∈ X, c x) ≤
        Real.exp (-(1 / 12 * min (y ^ 2 / V) (y / L))) := by
    intro l' hl'
    refine (sprob_le_of_le (f := fun X => Real.exp (l' * ∑ x ∈ X, c x)) (Real.exp_pos (l * y))
      (fun _ _ _ => (Real.exp_pos _).le) fun X _ _ h => Real.exp_le_exp.2 h).trans ?_
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (smean_exp_linear hk hc hL l').trans (Real.exp_le_exp.2 ?_)
    rw [← hV, hl', ← sq_abs, hl']
    have h5 : l ^ 2 * V * Real.exp (l * L) ≤ l ^ 2 * V * 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : l * (l * V) ≤ l * (y / 6) := mul_le_mul_of_nonneg_left h2 hl0
    nlinarith
  have h5 := key l (abs_of_nonneg hl0)
  have h6 := key (-l) (by rw [abs_neg, abs_of_nonneg hl0])
  refine (sprob_mono (Q := fun X => l * y ≤ l * (∑ x ∈ X, c x) ∨
    l * y ≤ -l * ∑ x ∈ X, c x) fun X _ _ h => ?_).trans
    ((sprob_or_le _ _ _).trans (by linarith))
  rcases le_abs.1 h with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h hl0)
  · right; rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left h hl0

end LastTools
