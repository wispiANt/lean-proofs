module

public import LargeN.Chernoff

@[expose] public section

/-! # Union bounds with the Chernoff bound -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

/-- Expectation of the indicator of `Q ⊆ R`. -/
lemma bE_ind_sub {α : Type} (p : ℝ) (Q : Finset α) :
    bE (fun _ => p) Q (fun R => if Q ⊆ R then 1 else 0) = p ^ #Q := by
  unfold bE
  rw [sum_eq_single_of_mem Q (mem_powerset.2 le_rfl)]
  · simp
  · intro R hR n
    have h : ¬ Q ⊆ R := fun h => n ((mem_powerset.1 hR).antisymm h)
    simp [h]

/-- Expectation of the indicator of `Q ∩ R = ∅`. -/
lemma bE_ind_disj {α : Type} (p : ℝ) (Q : Finset α) :
    bE (fun _ => p) Q (fun R => if Disjoint Q R then 1 else 0) = (1 - p) ^ #Q := by
  unfold bE
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · simp
  · intro R hR n
    have h : ¬ Disjoint Q R := fun h =>
      n ((disjoint_self_iff_empty _).1 (h.mono_left (mem_powerset.1 hR)))
    simp [h]

/-- `x^s e^{-b x^c}` is eventually at most `e`. -/
lemma ev_pow_mul_exp_le (s : ℝ) {b c e : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ s * Real.exp (-(b * (m : ℝ) ^ c)) ≤ e := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / c) b hb).comp
    (tendsto_rpow_atTop hc)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_le_const he] with m hm
  simp only [Function.comp] at hm
  rwa [← Real.rpow_mul (Nat.cast_nonneg m), mul_div_cancel₀ _ hc.ne', neg_mul] at hm

/-- The union bound: `m⁶` events with exponent `m^{1/40}/24`. -/
lemma conc_ev : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m ∧
    (m : ℝ) ^ 6 * (2 * Real.exp (-((m : ℝ) ^ (1 / 40 : ℝ) / 24))) ≤ 1 / 8 := by
  have h := ev_pow_mul_exp_le 6 (b := 1 / 24) (c := 1 / 40) (e := 1 / 16) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop 1))
  refine ⟨m₀, fun m hm => ⟨(h m hm).2, ?_⟩⟩
  have := (h m hm).1
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show 1 / 24 * (m : ℝ) ^ (1 / 40 : ℝ) = (m : ℝ) ^ (1 / 40 : ℝ) / 24 by ring] at this
  linarith

/-- Monotone form of the Chernoff exponent. -/
lemma conc_exponent {c E t B L : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (ht : 0 < t) (hEB : E ≤ B)
    (htB : t ≤ B) (hL : L * (8 * c * B) ≤ t ^ 2) (hL0 : 0 ≤ L) :
    2 * Real.exp (-t ^ 2 / (4 * c * (E + t))) ≤ 2 * Real.exp (-L) := by
  have h : L ≤ t ^ 2 / (4 * c * (E + t)) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ hL0).trans hL
    nlinarith
  have := Real.exp_le_exp.2 (neg_le_neg h)
  rw [neg_div]; linarith

/-- Exponent in part 1. -/
lemma conc_num1 {x q M : ℝ} (hx : 1 ≤ x) (hq : x ^ (-4 * ea) ≤ q) (hM : x ^ (2 / 5 : ℝ) ≤ M) :
    x ^ (1 / 40 : ℝ) / 24 * (8 * 1 * (q * M)) ≤ (x ^ (-(1 / 10) : ℝ) * q * M) ^ 2 := by
  have x0 : 0 < x := by linarith
  have q0 : 0 < q := (Real.rpow_pos_of_pos x0 _).trans_le hq
  have M0 : 0 < M := (Real.rpow_pos_of_pos x0 _).trans_le hM
  have h1 : x ^ (1 / 40 : ℝ) ≤ (x ^ (-(1 / 10) : ℝ)) ^ 2 * (q * M) := by
    calc x ^ (1 / 40 : ℝ) ≤ x ^ (-(1 / 10) + -(1 / 10) + (-4 * ea + 2 / 5) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by unfold ea; norm_num)
      _ = (x ^ (-(1 / 10) : ℝ)) ^ 2 * (x ^ (-4 * ea) * x ^ (2 / 5 : ℝ)) := by
          rw [Real.rpow_add x0, Real.rpow_add x0, Real.rpow_add x0]; ring
      _ ≤ _ := by gcongr
  have qM : 0 < q * M := by positivity
  have := mul_le_mul_of_nonneg_right h1 qM.le
  have h0 : 0 ≤ x ^ (1 / 40 : ℝ) * (q * M) := by positivity
  nlinarith

/-- Exponent in part 2. -/
lemma conc_num2 {x : ℝ} (hx : 1 ≤ x) :
    x ^ (1 / 40 : ℝ) / 24 * (8 * (3 / x ^ (1 / 8 : ℝ)) * 1) ≤ (x ^ (-(1 / 20) : ℝ)) ^ 2 := by
  have x0 : 0 < x := by linarith
  have h : x ^ (1 / 40 : ℝ) = (x ^ (-(1 / 20) : ℝ)) ^ 2 * x ^ (1 / 8 : ℝ) := by
    rw [sq, ← Real.rpow_add x0, ← Real.rpow_add x0]; norm_num
  have := Real.rpow_pos_of_pos x0 (1 / 8 : ℝ)
  rw [h]; apply le_of_eq; field_simp; norm_num

/-- Union bound for at most `m⁶` events. -/
lemma conc_union {α ι : Type} {S : Finset α} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ}
    {𝓐 : Finset ι} (hA : #𝓐 ≤ m ^ 6) {E : ι → Finset α → Prop} {e : ℝ} (he : 0 ≤ e)
    (hm : (m : ℝ) ^ 6 * e ≤ 1 / 8) (hE : ∀ A ∈ 𝓐, bernG (fun _ => p) S (E A) ≤ e) :
    bern p S (fun R => ∃ A ∈ 𝓐, E A R) ≤ 1 / 8 := by
  rw [bern_eq_bernG]
  refine (bernG_exists_le (fun _ => ⟨h0, h1⟩) 𝓐 E).trans ((sum_le_sum hE).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ?_ he).trans hm
  exact_mod_cast hA

theorem conc (h : ChernoffStmt) : ConcStmt := by
  obtain ⟨m₀, hm₀⟩ := conc_ev
  refine ⟨m₀, fun α β ι S p m 𝓐 I Q hm hp hp1 hA hQ hd => ?_⟩
  obtain ⟨m1, hev⟩ := hm₀ m hm
  have x1 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have x0 : (0 : ℝ) < m := by linarith
  have p0 : 0 < p := (Real.rpow_pos_of_pos x0 _).trans_le hp
  have hpp : ∀ _ : α, 0 ≤ p ∧ p ≤ 1 := fun _ => ⟨p0.le, hp1⟩
  have L0 : 0 ≤ (m : ℝ) ^ (1 / 40 : ℝ) / 24 := by positivity
  constructor
  · intro k hk
    refine conc_union p0.le hp1 hA (by positivity) hev fun A hAA => ?_
    obtain ⟨k2, hc⟩ := hk A hAA
    set M := max (#(I A) : ℝ) ((m : ℝ) ^ (2 / 5 : ℝ)) with hM
    have hM1 : (#(I A) : ℝ) ≤ M := le_max_left _ _
    have hM2 : (m : ℝ) ^ (2 / 5 : ℝ) ≤ M := le_max_right _ _
    have M0 : 0 < M := (Real.rpow_pos_of_pos x0 _).trans_le hM2
    have q0 : 0 < p ^ k A := by positivity
    have hq : (m : ℝ) ^ (-4 * ea) ≤ p ^ k A := by
      refine le_trans ?_ (pow_le_pow_of_le_one p0.le hp1 k2)
      rw [show -4 * ea = -2 * ea + -2 * ea by ring, Real.rpow_add x0, sq]
      gcongr
    have t0 : 0 < (m : ℝ) ^ (-(1 / 10) : ℝ) * p ^ k A * M := by positivity
    have hE : ∑ b ∈ I A, bE (fun _ => p) (Q A b) (fun R => if Q A b ⊆ R then 1 else 0) =
        p ^ k A * #(I A) := by
      rw [sum_congr rfl fun b hb => by rw [bE_ind_sub, hc b hb], sum_const, nsmul_eq_mul, mul_comm]
    have H := h α β (fun _ => p) S (I A) (Q A) (fun b R => if Q A b ⊆ R then 1 else 0) 1 _ hpp
      (hQ A hAA) (hd A hAA) (fun b R => by split_ifs <;> norm_num) one_pos t0
    rw [hE] at H
    refine (bernG_mono hpp fun R _ hR => ?_).trans (H.trans (conc_exponent one_pos (by positivity)
      t0 (mul_le_mul_of_nonneg_left hM1 q0.le) ?_ (conc_num1 x1 hq hM2) L0))
    · have : ∑ b ∈ I A, (if Q A b ⊆ R ∩ Q A b then (1 : ℝ) else 0) = #{b ∈ I A | Q A b ⊆ R} := by
        rw [← sum_boole]; exact sum_congr rfl fun b _ => by simp [subset_inter_iff]
      rw [this]; exact hR.le
    · rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num))
  · intro g hg hg1
    refine conc_union p0.le hp1 hA (by positivity) hev fun A hAA => ?_
    have c0 : 0 < 3 / (m : ℝ) ^ (1 / 8 : ℝ) := by positivity
    have t0 : 0 < (m : ℝ) ^ (-(1 / 20) : ℝ) := by positivity
    have hE : ∑ b ∈ I A, bE (fun _ => p) (Q A b)
        (fun R => (if b ∈ I A then g A b else 0) * if Disjoint (Q A b) R then 1 else 0) =
        ∑ b ∈ I A, (1 - p) ^ #(Q A b) * g A b :=
      sum_congr rfl fun b hb => by rw [bE_smul, bE_ind_disj, if_pos hb, mul_comm]
    have H := h α β (fun _ => p) S (I A) (Q A)
      (fun b R => (if b ∈ I A then g A b else 0) * if Disjoint (Q A b) R then 1 else 0) _ _ hpp
      (hQ A hAA) (hd A hAA) (fun b R => by
        by_cases hb : b ∈ I A
        · have := hg A hAA b hb
          rw [if_pos hb]
          split_ifs
          · rwa [mul_one]
          · rw [mul_zero]; exact ⟨le_rfl, c0.le⟩
        · rw [if_neg hb, zero_mul]; exact ⟨le_rfl, c0.le⟩) c0 t0
    rw [hE] at H
    have w : ∀ b, 0 ≤ (1 - p) ^ #(Q A b) ∧ (1 - p) ^ #(Q A b) ≤ 1 := fun b =>
      ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
    refine (bernG_mono hpp fun R _ hR => ?_).trans (H.trans (conc_exponent c0
      (sum_nonneg fun b hb => mul_nonneg (w b).1 (hg A hAA b hb).1) t0
      ((sum_le_sum fun b hb => mul_le_of_le_one_left (hg A hAA b hb).1 (w b).2).trans
        (hg1 A hAA))
      (Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)) (conc_num2 x1) L0))
    have : ∑ b ∈ I A, ((if b ∈ I A then g A b else 0) *
        if Disjoint (Q A b) (R ∩ Q A b) then 1 else 0) =
        ∑ b ∈ I A with Disjoint (Q A b) R, g A b := by
      rw [sum_filter]
      refine sum_congr rfl fun b hb => ?_
      have e : Disjoint (Q A b) (R ∩ Q A b) ↔ Disjoint (Q A b) R := by
        simp only [disjoint_left, mem_inter]; tauto
      simp [hb, e]
    rw [this]; exact hR.le

end LargeN
