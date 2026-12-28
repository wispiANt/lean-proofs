module

public import FixedProof.Locate.Place
public import FixedProof.Locate.Words

@[expose] public section

/-!
# (L2): lower bound of the normalisation
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

section
variable {α : Type*} [DecidableEq α]

lemma sum_es_erase (M : Finset α) (w : α → ℝ) (k : ℕ) : ∑ x ∈ M, es (M.erase x) w k = ((M.card : ℝ) - k) * es M w k := by
  have h : ∀ x ∈ M, es (M.erase x) w k = ∑ S ∈ M.powersetCard k, (∏ y ∈ S, w y) * (if x ∈ S then 0 else 1) := by
    intro x hx
    have hs : (M.erase x).powersetCard k = (M.powersetCard k).filter (fun S => x ∉ S) := by
      ext S; simp only [mem_powersetCard, mem_filter, subset_erase]; tauto
    rw [es, hs, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : x ∈ S <;> simp [hS]
  rw [sum_congr rfl h, sum_comm, es, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
  rw [← mul_sum, mul_comm]; congr 1
  have : ∑ x ∈ M, (if x ∈ S then (0 : ℝ) else 1) = ∑ x ∈ M, (1 : ℝ) - ∑ x ∈ M, (if x ∈ S then (1 : ℝ) else 0) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by split <;> ring
  rw [this, sum_ite_mem, inter_eq_right.2 h1, sum_const, sum_const, h2]; simp

/-- `(k+2) e_{k+2} ≥ m (N - k - 1) e_{k+1} - Σ (w - m)² e_k`, `m` the mean -/
lemma es_step {M : Finset α} {w : α → ℝ} (hw : ∀ x ∈ M, 0 ≤ w x) {m : ℝ} (hm : ∑ x ∈ M, (w x - m) = 0) (k : ℕ) :
    m * ((M.card : ℝ) - k - 1) * es M w (k + 1) - (∑ x ∈ M, (w x - m) ^ 2) * es M w k ≤ ((k : ℝ) + 2) * es M w (k + 2) := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · rw [es_eq_zero (k := k + 1) (by simp), es_eq_zero (k := k + 2) (by simp)]; simp
  have N0 : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hne
  have h1 := succ_mul_es (M := M) (w := w) (k + 1)
  have h2 := sum_es_erase M w (k + 1)
  obtain ⟨e, he⟩ : ∃ e : α → ℝ, ∀ x, e x = es (M.erase x) w (k + 1) := ⟨_, fun _ => rfl⟩
  simp only [← he] at h1 h2
  obtain ⟨b, hb⟩ : ∃ b : α → ℝ, ∀ x, b x = w x - m := ⟨_, fun _ => rfl⟩
  simp only [← hb] at hm ⊢
  have h3 : ∑ x ∈ M, w x * e x = m * ∑ x ∈ M, e x + ∑ x ∈ M, b x * e x := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [hb]; ring
  have h4 : 2 * M.card * ∑ x ∈ M, b x * e x = ∑ x ∈ M, ∑ y ∈ M, (b x - b y) * (e x - e y) := by
    have : ∀ x y, (b x - b y) * (e x - e y) = b x * e x - b x * e y - b y * e x + b y * e y := fun x y => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, hm]; ring
  have h5 : 2 * M.card * ∑ x ∈ M, b x ^ 2 = ∑ x ∈ M, ∑ y ∈ M, (b x - b y) ^ 2 := by
    have : ∀ x y, (b x - b y) ^ 2 = b x ^ 2 - 2 * b x * b y + b y ^ 2 := fun x y => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hm, mul_zero]; ring
  have h6 : ∑ x ∈ M, ∑ y ∈ M, -((b x - b y) ^ 2 * es M w k) ≤ ∑ x ∈ M, ∑ y ∈ M, (b x - b y) * (e x - e y) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => by
      by_cases hxy : x = y
      · subst hxy; simp
      rw [he, he, es_erase_sub hx hy hxy, show (b x - b y) * ((w y - w x) * es ((M.erase x).erase y) w k) = -((b x - b y) ^ 2 * es ((M.erase x).erase y) w k) by
        rw [hb, hb]; ring]
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact sum_le_sum_of_subset_of_nonneg (powersetCard_mono ((erase_subset _ _).trans (erase_subset _ _))) fun S hS _ =>
        prod_nonneg fun y hy => hw y ((mem_powersetCard.1 hS).1 hy)
  simp only [sum_neg_distrib, ← sum_mul] at h6
  rw [← h4, ← h5] at h6
  have h7 : -((∑ x ∈ M, b x ^ 2) * es M w k) ≤ ∑ x ∈ M, b x * e x := by
    refine le_of_mul_le_mul_left (a := 2 * (M.card : ℝ)) ?_ (by positivity)
    linarith
  push_cast at h1 h2
  rw [show (k : ℝ) + 2 = k + 1 + 1 by ring, h1, h3, h2]; linarith

/-- the elementary symmetric functions of weights near constant -/
lemma es_ge {M : Finset α} {w : α → ℝ} (hw : ∀ x ∈ M, 0 ≤ w x) {m : ℝ} (hm : ∑ x ∈ M, (w x - m) = 0) (m0 : 0 < m) :
    ∀ k : ℕ, 2 * k ≤ M.card → (M.card.choose k : ℝ) * m ^ k * (1 - 2 * k ^ 2 * (∑ x ∈ M, (w x - m) ^ 2) / (m * M.card) ^ 2) ≤ es M w k := by
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x ∈ M, (w x - m) ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun _ _ => sq_nonneg _
  have sm : ∑ x ∈ M, w x = m * M.card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hm; linarith
  have up : ∀ k, es M w k ≤ M.card.choose k * m ^ k := fun k => by
    rcases M.eq_empty_or_nonempty with rfl | hne
    · have := es_le_choose (M := (∅ : Finset α)) hw k
      rcases k with _ | k
      · simp [es]
      · rw [es_eq_zero (by simp)]; simp
    have N0 : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hne
    have := es_le_choose hw k
    rwa [sm, mul_div_assoc, div_self N0.ne', mul_one] at this
  have e0 : es M w 0 = 1 := by simp [es]
  have e1 : es M w 1 = m * M.card := by
    have := succ_mul_es (M := M) (w := w) 0
    simp only [Nat.cast_zero, zero_add, one_mul] at this
    rw [this, ← sm]; exact sum_congr rfl fun x _ => by simp [es]
  rw [← hV]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | _ | k
    · simp [e0]
    · have N0 : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
      rw [zero_add, e1, Nat.choose_one_right, pow_one]
      have : 0 ≤ 2 * ((1 : ℕ) : ℝ) ^ 2 * V / (m * M.card) ^ 2 := by positivity
      nlinarith [mul_pos N0 m0]
    · have st := es_step hw hm k
      rw [← hV] at st
      have i1 := ih (k + 1) (by omega) (by omega)
      have i0 := up k
      have hk' : 2 * ((k : ℝ) + 2) ≤ M.card := by exact_mod_cast hk
      have N0 : (0 : ℝ) < M.card := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                                       linarith
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have c1 : (M.card.choose (k + 1) : ℝ) * (k + 1) = M.card.choose k * (M.card - k) := by
        have := Nat.choose_succ_right_eq M.card k
        have h' : ((M.card - k : ℕ) : ℝ) = M.card - k := by push_cast [show k ≤ M.card by omega]; ring
        rw [← h']; exact_mod_cast this
      have c2 : (M.card.choose (k + 2) : ℝ) * (k + 2) = M.card.choose (k + 1) * (M.card - k - 1) := by
        have := Nat.choose_succ_right_eq M.card (k + 1)
        have h' : ((M.card - (k + 1) : ℕ) : ℝ) = M.card - k - 1 := by push_cast [show k + 1 ≤ M.card by omega]; ring
        rw [← h', show (k : ℝ) + 2 = ((k + 1 + 1 : ℕ) : ℝ) by push_cast; ring]; exact_mod_cast this
      obtain ⟨N, hN⟩ : ∃ N : ℝ, N = M.card := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A : ℝ, A = M.card.choose k := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = M.card.choose (k + 1) := ⟨_, rfl⟩
      obtain ⟨D, hD⟩ : ∃ D : ℝ, D = M.card.choose (k + 2) := ⟨_, rfl⟩
      have B0 : 0 ≤ B := by rw [hB]; exact Nat.cast_nonneg _
      rw [← hN] at st i1 N0 c1 c2 hk' ⊢
      rw [← hA] at i0 c1
      rw [← hB] at i1 c1 c2
      rw [← hD] at c2 ⊢
      push_cast at i1 ⊢
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      refine le_of_mul_le_mul_left (a := (k : ℝ) + 2) (le_trans ?_ st) (by positivity)
      have N1 : 0 < N - k - 1 := by linarith
      have N2 : 0 < N - k := by linarith
      have p1 := mul_le_mul_of_nonneg_left i1 (mul_nonneg m0.le N1.le)
      have p2 := mul_le_mul_of_nonneg_left i0 V0
      -- `A = B (k+1)/(N-k)`
      have a1 : A = B * (k + 1) / (N - k) := by rw [eq_div_iff N2.ne']; linarith
      have a2 : V * (A * m ^ k) ≤ B * (N - k - 1) * m ^ (k + 2) * (4 * (k + 1) * V / (m * N) ^ 2) := by
        have q1 : B * (N - k - 1) * m ^ (k + 2) * (4 * (k + 1) * V / (m * N) ^ 2) = V * B * (k + 1) * m ^ k * (4 * (N - k - 1) / N ^ 2) := by
          rw [mul_pow]; field_simp; ring
        have q2 : V * (A * m ^ k) = V * B * (k + 1) * m ^ k * (1 / (N - k)) := by rw [a1]; field_simp
        rw [q1, q2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ N2 (by positivity)]
        nlinarith
      have a3 : ((k : ℝ) + 2) * (D * m ^ (k + 1 + 1) * (1 - 2 * (k + 2) ^ 2 * V / (m * N) ^ 2)) =
          B * (N - k - 1) * m ^ (k + 2) * (1 - 2 * (k + 2) ^ 2 * V / (m * N) ^ 2) := by rw [← c2]; ring
      rw [a3]
      have a4 : m * (N - k - 1) * (B * m ^ (k + 1) * (1 - 2 * (k + 1) ^ 2 * V / (m * N) ^ 2)) - B * (N - k - 1) * m ^ (k + 2) * (4 * (k + 1) * V / (m * N) ^ 2) =
          B * (N - k - 1) * m ^ (k + 2) * (1 - 2 * (k + 2) ^ 2 * V / (m * N) ^ 2) + B * (N - k - 1) * m ^ (k + 2) * (2 * V / (m * N) ^ 2) := by ring
      have a5 : 0 ≤ B * (N - k - 1) * m ^ (k + 2) * (2 * V / (m * N) ^ 2) := by positivity
      linarith

end

variable {n : ℕ}

/-- **(L2)** -/
theorem tw_ge {H P : Finset (Fin n)} (hHP : Disjoint H P) {f g : Fin n → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (sf : ∑ x, (f x - 1) = 0) (sg : ∑ x, (g x - 1) = 0) (h4 : 4 * H.card ≤ n) (g4 : 4 * P.card ≤ n) (g2 : 2 ≤ P.card) :
    1 - 2 * (H.card : ℝ) ^ 2 * (∑ x, (f x - 1) ^ 2) / n ^ 2 - 8 * (P.card : ℝ) ^ 2 * (∑ x, (g x - 1) ^ 2) / n ^ 2 -
      2 * H.card * P.card * (∑ x, f x * g x) / n ^ 2 ≤ 𝔼 σ : Equiv.Perm (Fin n), (∏ x ∈ H, f (σ x)) * ∏ x ∈ P, g (σ x) := by
  rw [place_prod hHP, Fintype.card_fin]
  obtain ⟨h, hh⟩ : ∃ h, h = H.card := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = P.card := ⟨_, rfl⟩
  obtain ⟨Vf, hVf⟩ : ∃ V, V = ∑ x, (f x - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Vg, hVg⟩ : ∃ V, V = ∑ x, (g x - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ x, f x * g x := ⟨_, rfl⟩
  rw [← hh, ← hk, ← hVf, ← hVg, ← hW]
  rw [← hh] at h4; rw [← hk] at g4 g2
  have Vg0 : 0 ≤ Vg := by rw [hVg]; exact sum_nonneg fun _ _ => sq_nonneg _
  have W0 : 0 ≤ W := by rw [hW]; exact sum_nonneg fun x _ => mul_nonneg (hf x) (hg x)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast g2
  have h4' : 4 * (h : ℝ) ≤ n := by exact_mod_cast h4
  have g4' : 4 * (k : ℝ) ≤ n := by exact_mod_cast g4
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have tg : ∑ x, g x = n := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sg; linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = n.choose h := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (n - h).choose k := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  have C0' : 0 < C' := by rw [hC']; exact_mod_cast Nat.choose_pos (by omega)
  -- the repeats for given holes
  have inner : ∀ S ∈ powersetCard h (univ : Finset (Fin n)), C' * (1 - 8 * k ^ 2 * Vg / n ^ 2 - k / n * ∑ x ∈ S, g x) ≤ es Sᶜ g k := fun S hS => by
    have cS : (Sᶜ.card : ℝ) = n - h := by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]; push_cast [show h ≤ n by omega]; ring
    have cS' : Sᶜ.card = n - h := by rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ x ∈ S, g x := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; exact sum_nonneg fun x _ => hg x
    have sc : ∑ x ∈ Sᶜ, g x = n - s := by rw [← tg, hs, ← sum_add_sum_compl S g]; ring
    rw [← hs]
    by_cases hneg : 1 - 8 * k ^ 2 * Vg / n ^ 2 - k / n * s ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos C0'.le hneg).trans (es_nonneg (fun x _ => hg x) _)
    push Not at hneg
    have hcase : n / 2 ≤ n - s := by
      have a1 : 0 ≤ 8 * k ^ 2 * Vg / n ^ 2 := by positivity
      have a2 : k / n * s < 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ n0] at a2
      nlinarith
    have nh : 0 < (n : ℝ) - h := by linarith
    obtain ⟨m, hm⟩ : ∃ m, m = (n - s) / (n - h) := ⟨_, rfl⟩
    have m0 : 0 < m := by rw [hm]; exact div_pos (by linarith) nh
    have mn : m * (n - h) = n - s := by rw [hm]; field_simp
    have m1 : 1 - s / n ≤ m := by
      rw [hm, le_div_iff₀ nh]
      have : (1 - s / n) * (n - h) = n - s - h * (1 - s / n) := by field_simp
      have h5 : 0 ≤ 1 - s / n := by rw [sub_nonneg, div_le_one n0]; linarith
      nlinarith
    have sm : ∑ x ∈ Sᶜ, (g x - m) = 0 := by rw [sum_sub_distrib, sc, sum_const, nsmul_eq_mul, cS, mul_comm, mn, sub_self]
    have V1 : ∑ x ∈ Sᶜ, (g x - m) ^ 2 ≤ Vg := by
      have e : ∑ x ∈ Sᶜ, (g x - 1) ^ 2 = ∑ x ∈ Sᶜ, (g x - m) ^ 2 + 2 * (m - 1) * ∑ x ∈ Sᶜ, (g x - m) + ∑ x ∈ Sᶜ, (m - 1) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
      have : ∑ x ∈ Sᶜ, (g x - 1) ^ 2 ≤ Vg := by rw [hVg]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have p : 0 ≤ ∑ x ∈ Sᶜ, (m - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [e, sm] at this; linarith
    have G := es_ge (M := Sᶜ) (w := g) (fun x _ => hg x) sm m0 k (by rw [cS']; omega)
    rw [cS, mn, cS', ← hC'] at G
    refine le_trans ?_ G
    rw [mul_assoc C']
    refine mul_le_mul_of_nonneg_left ?_ C0'.le
    have b1 : 1 - k / n * s ≤ m ^ k := by
      have : 1 + (k : ℝ) * (-(s / n)) ≤ (1 + -(s / n)) ^ k := by
        refine one_add_mul_le_pow ?_ k
        have : s / n ≤ 1 := by rw [div_le_one n0]; linarith
        linarith
      have h5 : 0 ≤ 1 + -(s / n) := by have : s / n ≤ 1 := by rw [div_le_one n0]; linarith
                                       linarith
      calc 1 - k / n * s = 1 + (k : ℝ) * (-(s / n)) := by ring
        _ ≤ _ := this.trans (pow_le_pow_left₀ h5 (by linarith) k)
    have b2 : 2 * (k : ℝ) ^ 2 * (∑ x ∈ Sᶜ, (g x - m) ^ 2) / (n - s) ^ 2 ≤ 8 * k ^ 2 * Vg / n ^ 2 := by
      calc _ ≤ 2 * (k : ℝ) ^ 2 * Vg / (n / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    -- `m^k ≤ ` may exceed one
    obtain ⟨u, hu⟩ : ∃ u, u = 8 * (k : ℝ) ^ 2 * Vg / n ^ 2 := ⟨_, rfl⟩
    rw [← hu] at b2 hneg ⊢
    have u0 : 0 ≤ u := by rw [hu]; positivity
    have w0 : 0 ≤ k / n * s := by positivity
    calc 1 - u - k / n * s ≤ (1 - k / n * s) * (1 - u) := by nlinarith [mul_nonneg w0 u0]
      _ ≤ m ^ k * (1 - u) := mul_le_mul_of_nonneg_right b1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg m0.le _)
  obtain ⟨u, hu⟩ : ∃ u, u = 8 * (k : ℝ) ^ 2 * Vg / n ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  simp only [← hu] at inner ⊢
  -- the holes
  have c1 : (univ : Finset (Fin n)).card = n := by simp
  have F1 := es_ge (M := (univ : Finset (Fin n))) (w := f) (fun x _ => hf x) (m := 1) sf one_pos h (by rw [c1]; omega)
  rw [c1, ← hC, ← hVf, one_pow, mul_one, one_mul] at F1
  have tf : ∑ x, f x = n := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sf; linarith
  have F2 : es univ f h ≤ C := by
    have := es_le_choose (M := (univ : Finset (Fin n))) (fun x _ => hf x) h
    rwa [c1, tf, div_self n0.ne', one_pow, mul_one, ← hC] at this
  have F3 : ∑ S ∈ powersetCard h (univ : Finset (Fin n)), (∏ x ∈ S, f x) * ∑ x ∈ S, g x ≤ C * (2 * h / n * W) := by
    rcases Nat.eq_zero_or_pos h with h00 | hpos
    · rw [h00]; simp
    obtain ⟨j, hj⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    have e1 : ∀ S : Finset (Fin n), (∏ x ∈ S, f x) * ∑ x ∈ S, g x = ∑ x, g x * ((∏ y ∈ S, f y) * (if x ∈ S then 1 else 0)) := fun S => by
      rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
      rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ S) fun x hx => by rw [if_neg (mem_filter.1 hx).2]; ring, add_zero]
      rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun x hx => by rw [if_pos hx]; ring
    simp only [e1]
    rw [sum_comm]
    have e2 : ∀ x : Fin n, ∑ S ∈ powersetCard h (univ : Finset (Fin n)), g x * ((∏ y ∈ S, f y) * (if x ∈ S then (1 : ℝ) else 0)) ≤ f x * g x * n.choose j := fun x => by
      rw [← mul_sum, hj, sum_mem (fun _ => (1 : ℝ)) (mem_univ x) j]
      have : ∑ S ∈ (univ.erase x).powersetCard j, (∏ y ∈ S, f y) * (1 : ℝ) ≤ n.choose j := by
        simp only [mul_one]
        refine (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset _ _)) fun S _ _ => prod_nonneg fun y _ => hf y).trans ?_
        have := es_le_choose (M := (univ : Finset (Fin n))) (fun x _ => hf x) j
        rwa [c1, tf, div_self n0.ne', one_pow, mul_one] at this
      calc _ = f x * g x * ∑ S ∈ (univ.erase x).powersetCard j, (∏ y ∈ S, f y) * (1 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg (hf x) (hg x))
    refine (sum_le_sum fun x _ => e2 x).trans ?_
    rw [← sum_mul, ← hW]
    have e3 : (n.choose j : ℝ) ≤ C * (2 * h / n) := by
      have h1 := Nat.choose_succ_right_eq n j
      have h2 : ((n - j : ℕ) : ℝ) = n - j := by push_cast [show j ≤ n by omega]; ring
      have h3 : C * h = n.choose j * (n - j) := by rw [hC, ← h2, hj]; exact_mod_cast h1
      have h5 : (j : ℝ) ≤ h := by exact_mod_cast (by omega : j ≤ h)
      have h6 : C * (2 * h / n) = n.choose j * (2 * (n - j) / n) := by
        rw [show C * (2 * h / n) = 2 * (C * h) / n by ring, h3]; ring
      rw [h6]
      refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
      rw [le_div_iff₀ n0]; linarith
    calc W * n.choose j ≤ W * (C * (2 * h / n)) := mul_le_mul_of_nonneg_left e3 W0
      _ = _ := by ring
  have F4 : ∑ S ∈ powersetCard h (univ : Finset (Fin n)), (∏ x ∈ S, f x) * (C' * (1 - u - k / n * ∑ x ∈ S, g x)) ≤
      ∑ S ∈ powersetCard h univ, (∏ x ∈ S, f x) * es Sᶜ g k := sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (inner S hS) (prod_nonneg fun x _ => hf x)
  have F5 : ∑ S ∈ powersetCard h (univ : Finset (Fin n)), (∏ x ∈ S, f x) * (C' * (1 - u - k / n * ∑ x ∈ S, g x)) =
      C' * ((1 - u) * es univ f h - k / n * ∑ S ∈ powersetCard h univ, (∏ x ∈ S, f x) * ∑ x ∈ S, g x) := by
    unfold es; rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun S _ => by ring
  push_cast
  rw [← hC, ← hC', le_div_iff₀ (mul_pos C0 C0')]
  refine le_trans ?_ (F5.symm.le.trans F4)
  have F6 := mul_le_mul_of_nonneg_left F3 (div_nonneg (Nat.cast_nonneg k) n0.le)
  have F7 := mul_le_mul_of_nonneg_left F2 u0
  have F8 : k / n * (C * (2 * h / n * W)) = C * (2 * h * k * W / n ^ 2) := by field_simp
  rw [F8] at F6
  have F9 : C * (1 - 2 * h ^ 2 * Vf / n ^ 2 - u - 2 * h * k * W / n ^ 2) ≤ (1 - u) * es univ f h - k / n * ∑ S ∈ powersetCard h univ, (∏ x ∈ S, f x) * ∑ x ∈ S, g x := by linarith
  calc _ = C' * (C * (1 - 2 * h ^ 2 * Vf / n ^ 2 - u - 2 * h * k * W / n ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left F9 C0'.le

end Locate
