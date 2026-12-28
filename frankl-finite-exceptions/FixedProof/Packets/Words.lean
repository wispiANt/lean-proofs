module

public import FixedProof.Packets.World
public import FixedProof.Packets.Flow

@[expose] public section

/-!
# Laws of the words, exponential moments and tails

`X.U` is the mean over uniform words, `X.A s` the density of a word read with the time difference `s`.
-/

open Finset LastTools

namespace Packets

/-- the weight `1 / (1 + t²)` -/
noncomputable def w (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

lemma w_pos (t : ℝ) : 0 < w t := by unfold w; positivity
lemma w_le_one (t : ℝ) : w t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
lemma w_neg (t : ℝ) : w (-t) = w t := by unfold w; ring
lemma abs_mul_w (t : ℝ) : |t| * w t ≤ 1 := by
  unfold w; rw [← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
lemma sq_mul_w (t : ℝ) : t ^ 2 * w t ≤ 1 := by
  unfold w; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

/-- the sums over the grid are bounded -/
lemma sum_w {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (s : Finset ℤ) : ∑ u ∈ s, η * w (η * u) ≤ 5 := by
  have key : ∀ n : ℕ, ∑ u ∈ Icc (-(n : ℤ)) n, η * w (η * u) ≤ 1 + 4 * (η * n / (1 + η * n)) := by
    intro n
    induction n with
    | zero => simp [w]; exact h1
    | succ n ih =>
      have e : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert (-(n + 1 : ℤ)) (insert (n + 1 : ℤ) (Icc (-(n : ℤ)) n)) := by
        ext u; simp only [mem_Icc, mem_insert]; push_cast; omega
      rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
      have e2 : η * ((-(n + 1 : ℤ) : ℤ) : ℝ) = -(η * (n + 1)) := by push_cast; ring
      have e3 : η * (((n + 1 : ℤ)) : ℝ) = η * (n + 1) := by push_cast; ring
      rw [e2, e3, w_neg]
      have hn : (0 : ℝ) ≤ η * n := by positivity
      have h2 : η * w (η * (n + 1)) ≤ 2 * (η * (n + 1) / (1 + η * (n + 1)) - η * n / (1 + η * n)) := by
        have h3 : 0 < 1 + η * (n + 1) := by positivity
        have h4 : 0 < 1 + η * n := by positivity
        have h5 : η * (n + 1) / (1 + η * (n + 1)) - η * n / (1 + η * n) = η / ((1 + η * (n + 1)) * (1 + η * n)) := by
          field_simp; ring
        rw [h5, w, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + η * (n + 1)) * (1 + η * n) ≤ 2 * (1 + (η * (n + 1)) ^ 2) := by
          have h6 : η * n ≤ η * (n + 1) := by gcongr; linarith
          nlinarith [sq_nonneg (η * (n + 1) - 1), mul_le_mul h6 h6 hn (by positivity)]
        nlinarith
      push_cast; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s ⊆ Icc (-(n : ℤ)) n := by
    refine ⟨∑ u ∈ s, u.natAbs, fun u hu => ?_⟩
    have := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hu
    rw [mem_Icc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hn fun u _ _ => mul_nonneg h0.le (w_pos _).le).trans ((key n).trans ?_)
  have : η * n / (1 + η * n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

/-- Gaussian decay beats powers -/
noncomputable def cW : ℝ := 16 ^ 8 * (Nat.factorial 8) * Real.exp (1 / 16 + 1 / 4)

lemma cW_pos : 0 < cW := by unfold cW; positivity

lemma exp_le_w (t : ℝ) : Real.exp (|t| / 4 - t ^ 2 / 8) ≤ cW * w t ^ 8 := by
  have h1 := Real.pow_div_factorial_le_exp (1 / 16 + t ^ 2 / 16) (by positivity) 8
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (1 + t ^ 2) ^ 8 = 16 ^ 8 * (1 / 16 + t ^ 2 / 16) ^ 8 := by ring
  rw [w, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), h2]
  have h3 : |t| / 4 - t ^ 2 / 8 + (1 / 16 + t ^ 2 / 16) ≤ 1 / 16 + 1 / 4 := by
    nlinarith [sq_nonneg (|t| - 2), sq_abs t]
  calc _ ≤ Real.exp (|t| / 4 - t ^ 2 / 8) * (16 ^ 8 * (Real.exp (1 / 16 + t ^ 2 / 16) * (Nat.factorial 8))) := by gcongr
    _ = 16 ^ 8 * (Nat.factorial 8) * Real.exp (|t| / 4 - t ^ 2 / 8 + (1 / 16 + t ^ 2 / 16)) := by rw [Real.exp_add (|t| / 4 - t ^ 2 / 8)]; ring
    _ ≤ _ := by unfold cW; gcongr

/-- exponential moments of independent sums -/
lemma imean_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {p : ∀ i, Ω i → ℝ}
    (hp : IsProb p) {g : ∀ i, Ω i → ℝ} (hg : ∀ i a, |g i a| ≤ 1) :
    imean p (fun ω => Real.exp (∑ i, g i (ω i))) ≤ Real.exp (∑ i, (cmean (p i) (g i) + cmean (p i) fun a => g i a ^ 2)) := by
  simp only [Real.exp_sum]
  rw [imean_prod p fun i a => Real.exp (g i a)]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (hp.nonneg i a) (Real.exp_pos _).le) fun i _ => ?_
  refine le_trans ?_ (Real.add_one_le_exp _)
  have : ∀ a, p i a * Real.exp (g i a) ≤ p i a * g i a + p i a * g i a ^ 2 + p i a := fun a => by
    have := Real.abs_exp_sub_one_sub_id_le (hg i a)
    have := (abs_le.1 this).2
    nlinarith [hp.nonneg i a]
  refine (sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, hp.sum_one]; rfl

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- mean over the uniform words -/
noncomputable def U (g : (X.ι → Fin r) → ℝ) : ℝ := imean (fun _ _ => 1 / (r : ℝ)) g

/-- density of the word with time difference `s` -/
noncomputable def A (s : ℝ) (x : X.ι → Fin r) : ℝ := ∏ p, (1 - s * X.v p (x p))

lemma word_law (i : Fin r) {x y : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (g : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => g (X.Y i x y ω)) = X.U fun u => X.A (X.η * (y - x)) u * g u := by
  have e := sum_push (fun ω : X.ι → Out r X.N => ∏ p, wt X.η (X.v p) (ω p)) (fun ω p => rd i x y (ω p)) g
  have e' : X.E (fun ω => g (X.Y i x y ω)) = ∑ u, push (fun ω : X.ι → Out r X.N => ∏ p, wt X.η (X.v p) (ω p))
      (fun ω p => rd i x y (ω p)) u * g u := e.symm
  rw [e']
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, ← push_prod (fun p => wt X.η (X.v p)) (rd (N := X.N) i x y) u, A, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  rw [push_rd (X.sm p) hx hy, law]; push_cast; ring

lemma word_zero (i : Fin r) (g : (X.ι → Fin r) → ℝ) : X.E (fun ω => g (X.Y i 0 0 ω)) = X.U g := by
  rw [X.word_law i (by simp) (by simp)]; simp [A]

/-- the law depends on the time difference only -/
lemma word_shift (i i' : Fin r) {x y x' y' : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (hx' : |x'| ≤ X.N) (hy' : |y'| ≤ X.N)
    (h : y' - x' = y - x) (g : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => g (X.Y i x y ω)) = X.E fun ω => g (X.Y i' x' y' ω) := by
  rw [X.word_law i hx hy, X.word_law i' hx' hy']
  have : (y' : ℝ) - x' = y - x := by exact_mod_cast h
  rw [this]

lemma U_isProb : IsProb fun (_ : X.ι) (_ : Fin r) => 1 / (r : ℝ) := by
  have h := X.r3
  exact ⟨fun _ _ => by positivity, fun _ => by simp⟩

lemma sum_var : ∑ p, (∑ j, X.v p j ^ 2) / r = 1 := by
  have h := X.r3
  rw [← sum_div, X.v1, div_self (by positivity)]

lemma cm_drift (i : Fin r) {x y : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (p : X.ι) :
    (cmean (wt (N := X.N) X.η (X.v p)) fun ω => X.v p (rd i x y ω)) = -(X.η * (y - x)) * ((∑ j, X.v p j ^ 2) / r) := by
  rw [cmean, sum_rd (by have := X.hr; omega) X.η (X.v0 p) i hx hy]
  have : ∀ j, (1 - X.η * (y - x) * X.v p j) / r * X.v p j = X.v p j / r - X.η * (y - x) / r * X.v p j ^ 2 := fun j => by ring
  rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← sum_div, X.v0 p, ← mul_sum]; ring

lemma ητ_le {s : ℝ} (hs : |s| ≤ 2 * (X.η * X.N)) : |s| * (r * X.τ) ≤ 1 / 4 := by
  have h3 := X.r3
  have h4 := X.R_ge; have h5 := X.τ_pos
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have h6 : (r : ℝ) ^ 3 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [ηN] at hs
  calc |s| * (r * X.τ) ≤ 2 * (r ^ 2 * X.R) * (r * X.τ) := by gcongr
    _ = 2 * (r ^ 3 * 1 * (X.τ * X.R)) := by ring
    _ ≤ 2 * (r ^ 6 * r.factorial * (X.τ * X.R)) := by gcongr
    _ ≤ 1 / 4 := by have := X.small1; nlinarith

/-- exponential moments of the scores -/
lemma mgf (i : Fin r) {x y : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) {l : ℝ} (hl : |l| * (r * X.τ) ≤ 1) :
    X.E (fun ω => Real.exp (l * X.V (X.Y i x y ω))) ≤ Real.exp (-l * (X.η * (y - x)) + 2 * l ^ 2) := by
  have h3 := X.r3
  have hb : ∀ p j, |X.v p j| ≤ r * X.τ := fun p j => (X.v_le p j).trans (X.a_le p)
  have h1 := imean_exp X.isProb (g := fun p ω => l * X.v p (rd i x y ω)) fun p ω => by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb p _) (abs_nonneg _)).trans hl
  simp only [← mul_sum] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have e1 : ∀ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => l * X.v p (rd i x y ω)) =
      -l * (X.η * (y - x)) * ((∑ j, X.v p j ^ 2) / r) := fun p => by
    have := X.cm_drift i hx hy p
    calc _ = l * cmean (wt (N := X.N) X.η (X.v p)) (fun ω => X.v p (rd i x y ω)) := by
            rw [cmean, cmean, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this]; ring
  have e2 : ∀ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => (l * X.v p (rd i x y ω)) ^ 2) ≤
      2 * l ^ 2 * ((∑ j, X.v p j ^ 2) / r) := fun p => by
    rw [cmean, sum_rd (by have := X.hr; omega) X.η (X.v0 p) i hx hy fun j => (l * X.v p j) ^ 2, sum_div, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h5 : |X.η * (y - x) * X.v p j| ≤ 1 := by
      rw [abs_mul]
      have : |X.η * ((y : ℝ) - x)| ≤ 2 * (X.η * X.N) := by
        rw [abs_mul, abs_of_pos X.η_pos]
        have : |((y : ℝ) - x)| ≤ 2 * X.N := by
          have : |y - x| ≤ 2 * X.N := by rw [abs_le] at *; omega
          exact_mod_cast this
        nlinarith [X.η_pos]
      have h7 := X.ητ_le this
      exact (mul_le_mul_of_nonneg_left (hb p j) (abs_nonneg _)).trans (by linarith)
    have h6 : 1 - X.η * (y - x) * X.v p j ≤ 2 := by linarith [(abs_le.1 h5).1]
    calc _ ≤ 2 / (r : ℝ) * (l * X.v p j) ^ 2 := by gcongr
      _ = _ := by ring
  rw [sum_add_distrib]
  simp only [e1]
  rw [← mul_sum, X.sum_var]
  refine add_le_add (by linarith) ((sum_le_sum fun p _ => e2 p).trans ?_)
  rw [← mul_sum, X.sum_var, mul_one]

/-! ### tests -/

/-- a set of words that increases with the scores and agrees with `V ≥ 0` for `|V| > ϑ` -/
structure Test (ϑ : ℝ) (B : Finset (X.ι → Fin r)) : Prop where
  h0 : 0 ≤ ϑ
  h1 : ϑ ≤ 1
  mono : ∀ x y, (∀ p, x p = y p ∨ X.v p (x p) < X.v p (y p)) → x ∈ B → y ∈ B
  acc : ∀ x ∈ B, -ϑ ≤ X.V x
  rej : ∀ x, x ∉ B → X.V x ≤ ϑ

/-- acceptance against acceptance of `{u ≤ 0}` -/
noncomputable def bet (B : Finset (X.ι → Fin r)) (u : ℤ) (x : X.ι → Fin r) : ℝ := ind (x ∈ B) - ind (u ≤ 0)

variable {X}

lemma bet_sq (B : Finset (X.ι → Fin r)) (u : ℤ) (x : X.ι → Fin r) : X.bet B u x ^ 2 = |X.bet B u x| := by
  unfold bet ind; split_ifs <;> norm_num

lemma abs_bet_le (B : Finset (X.ι → Fin r)) (u : ℤ) (x : X.ι → Fin r) : |X.bet B u x| ≤ 1 := by
  unfold bet ind; split_ifs <;> norm_num

/-- **Tails** -/
lemma Test.tail {ϑ : ℝ} {B : Finset (X.ι → Fin r)} (h : X.Test ϑ B) (i : Fin r) {x y : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) :
    X.E (fun ω => X.bet B (y - x) (X.Y i x y ω) ^ 2) ≤ cW * w (X.η * (y - x)) ^ 8 := by
  set s : ℝ := X.η * (y - x) with hs
  have hs2 : |s| ≤ 2 * (X.η * X.N) := by
    rw [hs, abs_mul, abs_of_pos X.η_pos]
    have : |((y : ℝ) - x)| ≤ 2 * X.N := by
      have : |y - x| ≤ 2 * X.N := by rw [abs_le] at *; omega
      exact_mod_cast this
    nlinarith [X.η_pos]
  have h7 := X.ητ_le hs2
  have hl : |s / 4| * (r * X.τ) ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have h8 := X.mgf i hx hy hl
  rw [← hs] at h8
  refine le_trans ?_ (exp_le_w s)
  have h9 : ∀ ω, X.bet B (y - x) (X.Y i x y ω) ^ 2 ≤ Real.exp (|s| / 4) * Real.exp (s / 4 * X.V (X.Y i x y ω)) := by
    intro ω
    rw [bet_sq, ← Real.exp_add]
    by_cases hc : X.bet B (y - x) (X.Y i x y ω) = 0
    · rw [hc, abs_zero]; exact (Real.exp_pos _).le
    refine (abs_bet_le _ _ _).trans (Real.one_le_exp ?_)
    have h0 := h.h1
    by_cases h1 : X.Y i x y ω ∈ B <;> by_cases h2 : y - x ≤ 0
    · exact absurd (by simp [bet, ind, h1, h2]) hc
    · have h3 : (0 : ℝ) ≤ s := mul_nonneg X.η_pos.le (by have : (0:ℤ) ≤ y - x := by omega
                                                         exact_mod_cast this)
      have := h.acc _ h1
      rw [abs_of_nonneg h3]; nlinarith
    · have h3 : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos X.η_pos.le (by exact_mod_cast h2)
      have := h.rej _ h1
      rw [abs_of_nonpos h3]; nlinarith
    · exact absurd (by simp [bet, ind, h1, h2]) hc
  refine (X.E_mono fun ω _ => h9 ω).trans ?_
  rw [X.E_mul]
  refine (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

end World
end Packets
