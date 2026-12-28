module

public import FixedProof.Close.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Tilt vector and Abel summation bounds for Theorem 16

Auxiliary lemmas for `Close.CloseB`:
- `potF`, `tiltVec`, `sum_tiltVec`, `inner_prefVec_tiltVec`, `norm_sq_tiltVec_le`
- `abel_sum_ind`, `abel_sum_gauss`
- `sum_diff_log_le` (the `O(τ (1 + log(1/τ)))` tail bound on `∑ (a_j - a_{j-1}) log(2 + min(j, n - j))`)
-/

open Finset Real
open scoped BigOperators RealInnerProductSpace

namespace LastClose

/-! ## Helper: extend `a : Fin n → ℝ` to `ℕ → ℝ` by zero -/

/-- Zero-extension of `a : Fin n → ℝ` to `ℕ`. -/
def extF {n : ℕ} (a : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then a ⟨j, hj⟩ else 0

lemma extF_of_lt {n : ℕ} (a : Fin n → ℝ) {j : ℕ} (hj : j < n) : extF a j = a ⟨j, hj⟩ :=
  dite_eq_left hj

/-! ## The small shift vector `h` and potential `f` -/

/-- `f_j = C₁' log(1 + min(j, n - j) / D)` for `0 ≤ j ≤ n`. -/
noncomputable def potF (n : ℕ) (C1 D : ℝ) (j : ℕ) : ℝ :=
  C1 * Real.log (1 + min (j : ℝ) ((n : ℝ) - j) / D)

/-- `h_i = f_{i+1} - f_i` in `ℝⁿ`. -/
noncomputable def tiltVec (n : ℕ) (C1 D : ℝ) : Eucl n :=
  WithLp.equiv 2 (Fin n → ℝ) |>.symm fun i => potF n C1 D (i.val + 1) - potF n C1 D i.val

lemma potF_zero (n : ℕ) (C1 D : ℝ) : potF n C1 D 0 = 0 := by
  unfold potF
  simp [Nat.cast_nonneg]

lemma potF_n (n : ℕ) (C1 D : ℝ) : potF n C1 D n = 0 := by
  unfold potF
  simp [Nat.cast_nonneg]

lemma sum_tilt_prefix (n : ℕ) (C1 D : ℝ) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), tiltVec n C1 D i = potF n C1 D j := by
  induction j with
  | zero => simp [potF_zero]
  | succ j ih =>
    have hjl : j < n := Nat.lt_of_succ_le hj
    have hsplit : univ.filter (fun i : Fin n => i.val < j + 1) =
        insert ⟨j, hjl⟩ (univ.filter fun i : Fin n => i.val < j) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnm : (⟨j, hjl⟩ : Fin n) ∉ univ.filter (fun i : Fin n => i.val < j) := by simp
    rw [hsplit, sum_insert hnm, ih hjl.le]
    change (potF n C1 D (j + 1) - potF n C1 D j) + potF n C1 D j = potF n C1 D (j + 1)
    ring

lemma sum_tiltVec (n : ℕ) (C1 D : ℝ) : ∑ i : Fin n, tiltVec n C1 D i = 0 := by
  have : (univ : Finset (Fin n)) = univ.filter (fun i : Fin n => i.val < n) := by
    ext i; simp
  rw [this, sum_tilt_prefix n C1 D le_rfl, potF_n]

lemma inner_prefVec_tiltVec (n : ℕ) (C1 D : ℝ) {j : ℕ} (hj : j ≤ n) :
    ⟪prefVec n j, tiltVec n C1 D⟫ = potF n C1 D j := by
  rw [inner_eucl]
  have h1 : ∀ i : Fin n, prefVec n j i * tiltVec n C1 D i =
      (if i.val < j then tiltVec n C1 D i else 0) - ((j : ℝ) / n) * tiltVec n C1 D i := by
    intro i; simp only [prefVec_apply]; split_ifs <;> ring
  simp_rw [h1]
  rw [sum_sub_distrib, ← sum_filter, sum_tilt_prefix n C1 D hj, ← mul_sum, sum_tiltVec,
      mul_zero, sub_zero]

private lemma abs_min_step_le_one (n i : ℕ) (hi : i < n) :
    |((min (i + 1) (n - (i + 1)) : ℕ) : ℝ) - ((min i (n - i) : ℕ) : ℝ)| ≤ 1 := by
  have h1 : min (i + 1) (n - (i + 1)) ≤ min i (n - i) + 1 := by omega
  have h2 : min i (n - i) ≤ min (i + 1) (n - (i + 1)) + 1 := by omega
  rw [abs_le]; constructor
  · have h2r : ((min i (n - i) : ℕ) : ℝ) ≤ ((min (i + 1) (n - (i + 1)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast h2
    linarith
  · have h1r : ((min (i + 1) (n - (i + 1)) : ℕ) : ℝ) ≤ ((min i (n - i) : ℕ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith

private lemma sum_inv_sq_shift_le (D : ℝ) (hD : 1 ≤ D) (m : ℕ) :
    ∑ l ∈ range m, (1 / (D + l) ^ 2) ≤ 2 / D := by
  rcases m with _ | m
  · simp; positivity
  · suffices h : ∑ l ∈ range (m + 1), (1 / (D + l) ^ 2) ≤ 2 / D - 1 / (D + m) by
      linarith [show 0 ≤ 1 / (D + m) by positivity]
    induction m with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, range_one, sum_singleton]
      simp only [Nat.cast_zero, add_zero]
      have h1 : 1 / D ^ 2 ≤ 1 / D := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 2 / D - 1 / D = 1 / D := by ring
      linarith
    | succ m ih =>
      rw [sum_range_succ]
      have hstep : 1 / (D + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
          1 / (D + (m : ℝ)) - 1 / (D + ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      push_cast at ih hstep ⊢; linarith

lemma norm_sq_tiltVec_le {n : ℕ} {C1 D : ℝ} (hC1 : 0 ≤ C1) (hD : 1 ≤ D) :
    ‖tiltVec n C1 D‖ ^ 2 ≤ 6 * C1 ^ 2 / D := by
  rw [norm_sq_eucl]
  let idx : Fin n → ℕ := fun i => min (min i.val (n - i.val)) (min (i.val + 1) (n - (i.val + 1)))
  have hterm : ∀ i : Fin n, tiltVec n C1 D i ^ 2 ≤ C1 ^ 2 / (D + (idx i : ℝ)) ^ 2 := by
    intro i
    set a := min i.val (n - i.val)
    set b := min (i.val + 1) (n - (i.val + 1))
    set c := min a b
    have hd_ab : |((b : ℝ) - a)| ≤ 1 := abs_min_step_le_one n i.val i.2
    have hlog : |Real.log (1 + (b : ℝ) / D) - Real.log (1 + (a : ℝ) / D)| ≤ 1 / (D + c) := by
      have hpos_a : 0 < 1 + (a : ℝ) / D := by positivity
      have hpos_b : 0 < 1 + (b : ℝ) / D := by positivity
      rcases le_total a b with h | h
      · have hc : c = a := min_eq_left h
        rw [hc, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos_a (by gcongr)))]
        rw [← Real.log_div hpos_b.ne' hpos_a.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hpos_b hpos_a)
        have hdiff : (1 + (b : ℝ) / D) / (1 + (a : ℝ) / D) - 1 = ((b : ℝ) - a) / (D + a) := by
          field_simp; ring
        rw [hdiff] at this
        exact this.trans (div_le_div_of_nonneg_right (abs_le.mp hd_ab).2 (by positivity))
      · have hc : c = b := min_eq_right h
        rw [hc, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hpos_b (by gcongr))),
            neg_sub, ← Real.log_div hpos_a.ne' hpos_b.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hpos_a hpos_b)
        have hdiff : (1 + (a : ℝ) / D) / (1 + (b : ℝ) / D) - 1 = ((a : ℝ) - b) / (D + b) := by
          field_simp; ring
        rw [hdiff] at this
        exact this.trans (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hd_ab).1]) (by positivity))
    have hval : |tiltVec n C1 D i| ≤ C1 / (D + c) := by
      change |potF n C1 D (i.val + 1) - potF n C1 D i.val| ≤ _
      unfold potF
      have ea : min (i.val : ℝ) ((n : ℝ) - i.val) = a := by
        dsimp only [a]; rw [Nat.cast_min, Nat.cast_sub i.2.le]
      have eb : min ((i.val + 1 : ℕ) : ℝ) ((n : ℝ) - (i.val + 1 : ℕ)) = b := by
        dsimp only [b]; rw [Nat.cast_min, Nat.cast_sub (by omega : i.val + 1 ≤ n)]
      rw [ea, eb, ← mul_sub, abs_mul, abs_of_nonneg hC1]
      exact (mul_le_mul_of_nonneg_left hlog hC1).trans_eq (by ring)
    calc tiltVec n C1 D i ^ 2 = |tiltVec n C1 D i| ^ 2 := (sq_abs _).symm
      _ ≤ (C1 / (D + c)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hval 2
      _ = C1 ^ 2 / (D + (idx i : ℝ)) ^ 2 := by
          have hc_eq : c = idx i := rfl
          rw [hc_eq, div_pow]
  have hfib : ∀ l : ℕ, (univ.filter fun i : Fin n => idx i = l).card ≤ 3 := by
    intro l
    have hsub : (univ.filter fun i : Fin n => idx i = l).image Fin.val ⊆
        {l, n - l - 1, n - l} := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hl := (mem_filter.mp hi).2
      have hi2 := i.2
      simp only [mem_insert, mem_singleton]; dsimp only [idx] at hl; omega
    have hc1 := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective] at hc1
    exact hc1.trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
  have hidx_lt : ∀ i : Fin n, idx i < n := fun i => by
    have := i.2; dsimp only [idx]; omega
  calc ∑ i : Fin n, tiltVec n C1 D i ^ 2
      ≤ ∑ i : Fin n, C1 ^ 2 / (D + (idx i : ℝ)) ^ 2 := sum_le_sum fun i _ => hterm i
    _ = ∑ l ∈ range n, ((univ.filter fun i : Fin n => idx i = l).card : ℝ) * (C1 ^ 2 / (D + l) ^ 2) := by
        rw [← sum_fiberwise_of_maps_to (g := idx) (t := range n) (fun i _ => mem_range.mpr (hidx_lt i))]
        refine sum_congr rfl fun l _ => ?_
        have : ∑ i ∈ univ.filter (fun i : Fin n => idx i = l), C1 ^ 2 / (D + (idx i : ℝ)) ^ 2 =
            ∑ _i ∈ univ.filter (fun i : Fin n => idx i = l), C1 ^ 2 / (D + l) ^ 2 :=
          sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        rw [this, sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ range n, 3 * (C1 ^ 2 / (D + l) ^ 2) := by
        refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hfib l
    _ = 3 * C1 ^ 2 * ∑ l ∈ range n, (1 / (D + l) ^ 2) := by
        rw [mul_sum]; refine sum_congr rfl fun l _ => by ring
    _ ≤ 3 * C1 ^ 2 * (2 / D) := by gcongr; exact sum_inv_sq_shift_le D hD n
    _ = 6 * C1 ^ 2 / D := by ring

/-! ## Summation by parts -/

lemma abel_sum_zero {n : ℕ} (a : Fin n → ℝ) (b : ℕ → ℝ) (hb0 : b 0 = 0) (hbn : b n = 0) :
    ∑ i : Fin n, a i * (b (i.val + 1) - b i.val) =
      ∑ j ∈ Ico 1 n, (extF a (j - 1) - extF a j) * b j := by
  rcases n with _ | n
  · simp
  have hrw_fin : ∑ i : Fin (n + 1), a i * (b (i.val + 1) - b i.val) =
      ∑ k ∈ range (n + 1), extF a k * (b (k + 1) - b k) := by
    have hcongr : ∑ i : Fin (n + 1), a i * (b (i.val + 1) - b i.val) =
        ∑ i : Fin (n + 1), extF a i.val * (b (i.val + 1) - b i.val) :=
      sum_congr rfl fun i _ => by rw [extF_of_lt a i.2]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun k => extF a k * (b (k + 1) - b k))]
  rw [hrw_fin]
  simp_rw [mul_sub, sum_sub_distrib]
  have hs1 : ∑ k ∈ range (n + 1), extF a k * b (k + 1) =
      ∑ j ∈ Ico 1 (n + 1), extF a (j - 1) * b j := by
    rw [sum_range_succ, hbn, mul_zero, add_zero]
    refine sum_bij (fun k _ => k + 1) (fun k hk => by simp at hk ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun j hj => by
        simp at hj; exact ⟨j - 1, by simp; omega, by omega⟩)
      (fun k _ => by simp)
  have hs2 : ∑ k ∈ range (n + 1), extF a k * b k =
      ∑ j ∈ Ico 1 (n + 1), extF a j * b j := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1), hb0, mul_zero, zero_add]
  rw [hs1, hs2, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => by ring

lemma abel_sum_ind {n d : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (X : Finset (Fin n)) (hX : X.card = d) :
    ∑ i ∈ X, a i =
      ∑ j ∈ Ico 1 n, (extF a (j - 1) - extF a j) *
        (((X ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j) := by
  let b : ℕ → ℝ := fun j => ((X ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j
  have hb0 : b 0 = 0 := by simp [b, Last.inside]
  have hbn : b n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [b, Finset.eq_empty_of_isEmpty X, ← hX]
    have : X ∩ Last.inside n n = X := by ext y; simp [Last.inside]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [b, this, hX]; field_simp; ring
  have hstep : ∀ i : Fin n, b (i.val + 1) - b i.val =
      (if i ∈ X then (1 : ℝ) else 0) - (d : ℝ) / n := by
    intro i
    have hins : Last.inside n (i.val + 1) = insert i (Last.inside n i.val) := by
      ext y; simp only [Last.inside, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnm : i ∉ X ∩ Last.inside n i.val := by simp [Last.inside]
    have hcard : ((X ∩ Last.inside n (i.val + 1)).card : ℝ) - ((X ∩ Last.inside n i.val).card : ℝ) =
        if i ∈ X then 1 else 0 := by
      rw [hins]
      by_cases hi : i ∈ X
      · rw [ite_eq_left hi]
        have : X ∩ insert i (Last.inside n i.val) = insert i (X ∩ Last.inside n i.val) := by
          ext y; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨h1, h2⟩ =>
            h2.elim (fun he => Or.inl he) (fun h => Or.inr ⟨h1, h⟩),
            fun h => h.elim (fun he => ⟨he ▸ hi, Or.inl he⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        rw [this, card_insert_of_notMem hnm]; push_cast; ring
      · rw [ite_eq_right hi]
        have : X ∩ insert i (Last.inside n i.val) = X ∩ Last.inside n i.val := by
          ext y; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨h1, h2⟩ =>
            ⟨h1, h2.elim (fun he => absurd (he ▸ h1) hi) id⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        rw [this, sub_self]
    dsimp only [b]; push_cast; linarith
  have h1 := abel_sum_zero a b hb0 hbn
  rw [← h1]
  have hsum : ∑ i : Fin n, a i * (b (i.val + 1) - b i.val) = ∑ i : Fin n, (if i ∈ X then a i else 0) := by
    simp_rw [hstep, mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
    refine sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hsum, ← sum_filter, show univ.filter (· ∈ X) = X by ext i; simp]

lemma abel_sum_gauss {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (g : Eucl n) :
    ⟪WithLp.equiv 2 (Fin n → ℝ) |>.symm a, g⟫ =
      ∑ j ∈ Ico 1 n, (extF a (j - 1) - extF a j) * ⟪prefVec n j, g⟫ := by
  let b : ℕ → ℝ := fun j => ⟪prefVec n j, g⟫
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [inner_eucl]; simp [prefVec_apply]
  have hbn : b n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only [b]; rw [inner_eucl]; simp
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only [b]; rw [inner_eucl]
    have : ∀ i : Fin n, prefVec n n i = 0 := fun i => by
      simp [prefVec_apply, i.2, div_self hnr]
    simp [this]
  have hstep : ∀ i : Fin n, b (i.val + 1) - b i.val = g i - (1 / (n : ℝ)) * ∑ k : Fin n, g k := by
    intro i
    have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos i)
    dsimp only [b]; rw [← inner_sub_left, inner_eucl]
    have hdiff : ∀ k : Fin n, prefVec n (i.val + 1) k - prefVec n i.val k =
        (if k = i then (1 : ℝ) else 0) - 1 / (n : ℝ) := by
      intro k; simp only [prefVec_apply]; push_cast
      by_cases hk : k = i
      · subst hk; simp only [ite_true, show k.val < k.val + 1 by omega, lt_self_iff_false,
          ite_false]; field_simp; ring
      · have hiff : k.val < i.val + 1 ↔ k.val < i.val := by
          have : k.val ≠ i.val := fun h => hk (Fin.ext h); omega
        simp only [hiff, hk, ite_false]; field_simp; ring
    simp only [PiLp.sub_apply]
    simp_rw [hdiff, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i), ← mul_sum]
  have h1 := abel_sum_zero a b hb0 hbn
  rw [← h1]
  simp_rw [hstep, mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
  rw [inner_eucl]; rfl

/-! ## Telescoping of `extF a j - extF a (j - 1)` -/

lemma sum_extF_diff {n : ℕ} (a : Fin n → ℝ) (hn : 0 < n) :
    ∑ j ∈ Ico 1 n, (extF a j - extF a (j - 1)) = a ⟨n - 1, by omega⟩ - a ⟨0, hn⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have hsub : ∑ j ∈ Ico 1 (k + 1), (extF a j - extF a (j - 1)) =
          extF a k - extF a 0 := by
        let a' : Fin (k + 1) → ℝ := fun i => a ⟨i.val, by omega⟩
        have heq : ∑ j ∈ Ico 1 (k + 1), (extF a j - extF a (j - 1)) =
            ∑ j ∈ Ico 1 (k + 1), (extF a' j - extF a' (j - 1)) := by
          refine sum_congr rfl fun j hj => ?_
          have hj2 := (mem_Ico.mp hj).2
          simp only [extF_of_lt a (by omega : j < k + 2), extF_of_lt a (by omega : j - 1 < k + 2),
            extF_of_lt a' hj2, extF_of_lt a' (by omega : j - 1 < k + 1), a']
        rw [heq, ih a' (by omega)]
        simp [extF_of_lt a (by omega : k < k + 2), extF_of_lt a (by omega : 0 < k + 2), a']
      rw [hsub]
      simp [extF_of_lt a (by omega : k + 1 < k + 2), extF_of_lt a (by omega : k < k + 2),
        extF_of_lt a (by omega : 0 < k + 2)]

end LastClose
