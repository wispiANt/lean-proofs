module

public import FixedProof.Locate.Uniform
public import FixedProof.LastTools.SmallBall2

@[expose] public section

/-!
# Partners

`b ≥ 2` rows of a layout on `N` labels, a vector `c` of sum `A ≥ κ`. With probability `≥ c₁` all row scores are `≥ κ / (2 b)`.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {b N d h g : ℕ}

lemma ex_shift_gen {c : Fin N → ℝ} (h2 : 2 ≤ N) (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 ≤ 1) (a : Fin N → ℝ) (T : Finset (Fin N)) :
    𝔼 σ : Equiv.Perm (Fin N), (∑ x ∈ T, a x * c (σ x)) ^ 2 ≤ (∑ x ∈ T, a x ^ 2) / (N - 1) := by
  have n2 : (2 : ℝ) ≤ N := by exact_mod_cast h2
  have R0 : 0 ≤ (∑ x ∈ T, a x ^ 2) / ((N : ℝ) - 1) := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x, c x ^ 2 := ⟨_, rfl⟩
  rw [← hV] at h1
  rcases (hV ▸ sum_nonneg fun x _ => sq_nonneg (c x) : 0 ≤ V).eq_or_lt with e | hp
  · have : ∀ x, c x = 0 := fun x => by
      have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (c x)).1 (hV ▸ e.symm) x (mem_univ x)
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    simp only [this, mul_zero, sum_const_zero]; simpa using R0
  · have sV := Real.sqrt_pos.2 hp
    have := ex_shift_one h2 (c := fun x => c x / √V) (by rw [← sum_div, h0, zero_div])
      (by simp only [div_pow, ← sum_div, ← hV, Real.sq_sqrt hp.le]; exact div_self hp.ne') a T
    have e : ∀ σ : Equiv.Perm (Fin N), (∑ x ∈ T, a x * c (σ x)) ^ 2 = V * (∑ x ∈ T, a x * (c (σ x) / √V)) ^ 2 := fun σ => by
      have : ∑ x ∈ T, a x * (c (σ x) / √V) = (∑ x ∈ T, a x * c (σ x)) / √V := by rw [sum_div]; exact sum_congr rfl fun x _ => by ring
      rw [this, div_pow, Real.sq_sqrt hp.le]; field_simp
    rw [expect_congr rfl fun σ _ => e σ, ex_mul]
    calc _ ≤ 1 * ((∑ x ∈ T, a x ^ 2) / ((N : ℝ) - 1)) := mul_le_mul h1 this (ex_nonneg fun _ => sq_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- independent uniform permutations of the letters of the packets keep all row scores small with positive probability -/
lemma words_small (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) : ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (k : ℕ) (v : Fin k → Fin b → ℝ) (γ : ℝ),
    (∀ p, ∑ j, v p j = 0) → ∑ p, ∑ j, v p j ^ 2 ≤ 1 → (∀ p j, |v p j| ≤ γ) → γ ≤ γ₀ →
    c ≤ 𝔼 π : Fin k → Equiv.Perm (Fin b), if ∀ i, -ε ≤ score v (fun p => π p i) then (1 : ℝ) else 0 := by
  haveI : NeZero b := ⟨by omega⟩
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨c, τ₀, c0, τ0, H⟩ := small_ball_pos (Fin b) (C := 1) zero_le_one hε
  refine ⟨c, τ₀ / b, c0, by positivity, fun k v γ h0 h1 hγ hγ0 => ?_⟩
  set K : ℝ := ((Fintype.card (Equiv.Perm (Fin b)) : ℕ) : ℝ) with hK
  have K0 : 0 < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  have hp : IsProb (Ω := fun _ : Fin k => Equiv.Perm (Fin b)) fun _ _ => 1 / K :=
    ⟨fun _ _ => by positivity, fun _ => by rw [sum_const, nsmul_eq_mul, card_univ, ← hK]; field_simp⟩
  have cm : ∀ f : Equiv.Perm (Fin b) → ℝ, cmean (fun _ => 1 / K) f = 𝔼 π, f π := fun f => by
    unfold cmean; rw [← mul_sum, expect_eq_sum_div_card, card_univ, ← hK]; ring
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · have g1 := H hp (fun p π j => v p (π j)) (fun p => p.elim0) (τ := 0) le_rfl τ0.le (fun p => p.elim0) (fun t => by
      simp only [univ_eq_empty, sum_empty, one_mul]; exact sum_nonneg fun _ _ => sq_nonneg _)
    have c1 : c ≤ 1 := g1.trans (by
      unfold imean
      simp
      split <;> norm_num)
    refine c1.trans (le_of_eq ?_)
    have : ∀ π : Fin 0 → Equiv.Perm (Fin b), (∀ i, -ε ≤ score v fun p => π p i) := fun π i => by simp [score, hε.le]
    simp [this]
  have γ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ ⟨0, kp⟩ ⟨0, by omega⟩)
  have g := H hp (fun p π j => v p (π j)) (fun p j => by
      rw [cm]
      have := ex_one_label j (v p)
      rw [this, expect_eq_sum_div_card, h0, zero_div]) (τ := b * γ) (by positivity) (by
        rw [le_div_iff₀ (by linarith)] at hγ0; linarith) (fun p π => by
      have : ∀ j, v p (π j) ^ 2 ≤ γ ^ 2 := fun j => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ _ _) 2
      refine (sum_le_sum fun j _ => this j).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      gcongr; nlinarith) (fun t => by
      have : ∀ p, cmean (fun _ => 1 / K) (fun π : Equiv.Perm (Fin b) => (∑ j, t j * v p (π j)) ^ 2) ≤ (∑ j, t j ^ 2) * ∑ j, v p j ^ 2 := fun p => by
        rw [cm]
        refine ex_le fun π => (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
        rw [Equiv.sum_comp π fun j => v p j ^ 2]
      refine (sum_le_sum fun p _ => this p).trans ?_
      rw [← mul_sum, one_mul]
      exact mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) h1)
  refine g.trans ?_
  have im : ∀ F : (Fin k → Equiv.Perm (Fin b)) → ℝ, imean (Ω := fun _ => Equiv.Perm (Fin b)) (fun (_ : Fin k) _ => 1 / K) F = 𝔼 π, F π := fun F => by
    unfold imean
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin, sum_div]
    refine sum_congr rfl fun π _ => ?_
    rw [prod_const, card_univ, Fintype.card_fin]; push_cast; rw [one_div, inv_pow, ← hK]; ring
  rw [im]
  refine ex_mono fun π => ?_
  by_cases hs : ∑ j, (∑ p, v p (π p j)) ^ 2 ≤ ε ^ 2
  · rw [if_pos hs, if_pos]
    intro i
    have h1 : (∑ p, v p (π p i)) ^ 2 ≤ ε ^ 2 := (single_le_sum (f := fun j => (∑ p, v p (π p j)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hs
    exact (abs_le.1 (abs_le_of_sq_le_sq h1 hε.le)).1
  · rw [if_neg hs]; split <;> norm_num

theorem partner (b : ℕ) (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : ∃ c₁ ε : ℝ, 0 < c₁ ∧ 0 < ε ∧ ∀ {N d h g : ℕ} (L : Layout b N d h g) (c : Fin N → ℝ) (γ : ℝ),
    κ ≤ ∑ x, c x → ∑ x, c x ^ 2 ≤ 1 → (∀ x, |c x| ≤ γ) → γ ≤ ε → 2 ≤ N → ((np L).card : ℝ) ≤ ε * N →
    c₁ ≤ 𝔼 τ : Equiv.Perm (Fin N), 𝔼 π : Fin L.k → Equiv.Perm (Fin b),
      if ∀ i, κ / (2 * b) ≤ Last.lin c (lab L i τ fun p => π p i) then (1 : ℝ) else 0 := by
  haveI : NeZero b := ⟨by omega⟩
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  set e := κ / (8 * b) with he
  have e0 : 0 < e := by positivity
  obtain ⟨c0, γ₀, c00, γ00, W⟩ := words_small b hb e0
  refine ⟨c0 / 2, min (γ₀ / 2) (min (1 / (8 * b)) (e ^ 2 / (4 * b))), by positivity, by positivity, fun {N d h g} L c γ hA h2 hγ hγ1 hN hs => ?_⟩
  have g1 := hγ1.trans (min_le_left _ _)
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have s1 : ((np L).card : ℝ) ≤ 1 / (8 * b) * N := hs.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have s2 : ((np L).card : ℝ) ≤ e ^ 2 / (4 * b) * N := hs.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  set A := ∑ x, c x with hAd
  have A0 : 0 < A := by linarith
  let c' : Fin N → ℝ := fun x => c x - A / N
  have c1 : ∑ x, c' x = 0 := by
    simp only [c', sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← hAd]; field_simp; ring
  have c2 : ∑ x, c' x ^ 2 ≤ 1 := by
    have : ∀ x, c' x ^ 2 = c x ^ 2 - 2 * (A / N) * c x + (A / N) ^ 2 := fun x => by simp only [c']; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hAd]
    have : (N : ℝ) * (A / N) ^ 2 = A / N * A := by field_simp
    have h3 : 0 ≤ A / N * A := by positivity
    linarith
  -- the shifts
  have sh : ∀ i τ, shiftR L c i τ = A / b + A / N * ∑ x ∈ np L, coef L i x + ∑ x ∈ np L, coef L i x * c' (τ x) := fun i τ => by
    have h1 := sum_pk_add_np L fun x => c (τ x)
    rw [Equiv.sum_comp τ c, ← univ_product_univ, sum_product] at h1
    have h3 : shiftR L c i τ = ∑ x ∈ L.S i, c (τ x) + (A - ∑ x ∈ np L, c (τ x)) / b := by
      unfold shiftR pmean; rw [← sum_div]; congr 2; linarith
    have h4 : ∑ x ∈ np L, coef L i x * c (τ x) = ∑ x ∈ L.S i, c (τ x) - (∑ x ∈ np L, c (τ x)) / b := by
      unfold coef
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, inter_eq_right.2 (S_subset_np L i), ← mul_sum]; ring
    have h5 : ∑ x ∈ np L, coef L i x * c' (τ x) = ∑ x ∈ np L, coef L i x * c (τ x) - A / N * ∑ x ∈ np L, coef L i x := by
      simp only [c', mul_sub, sum_sub_distrib, ← sum_mul]; ring
    rw [h3, h5, h4]; ring
  have cf : ∀ i, |∑ x ∈ np L, coef L i x| ≤ (np L).card := fun i => (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun x _ => abs_le_of_sq_le_sq' (by simpa using coef_sq L i x) zero_le_one |> abs_le.2).trans_eq (by simp))
  have sh1 : ∀ i, |A / N * ∑ x ∈ np L, coef L i x| ≤ A / (8 * b) := fun i => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < A / N)]
    calc A / N * |∑ x ∈ np L, coef L i x| ≤ A / N * (1 / (8 * b) * N) := by gcongr; exact (cf i).trans s1
      _ = _ := by field_simp
  have mom : ∀ i, 𝔼 τ : Equiv.Perm (Fin N), (∑ x ∈ np L, coef L i x * c' (τ x)) ^ 2 ≤ e ^ 2 / (2 * b) := fun i => by
    refine (ex_shift_gen hN c1 c2 _ _).trans ?_
    have h1 : ∑ x ∈ np L, coef L i x ^ 2 ≤ (np L).card := (sum_le_sum fun x _ => coef_sq L i x).trans_eq (by simp)
    rw [div_le_iff₀ (by linarith)]
    refine (h1.trans s2).trans ?_
    have : 0 < e ^ 2 / (4 * b) := by positivity
    have e3 : e ^ 2 / (2 * b) = 2 * (e ^ 2 / (4 * b)) := by field_simp; ring
    rw [e3]; nlinarith
  -- bad shifts
  let G : Equiv.Perm (Fin N) → ℝ := fun τ => ∑ i, (∑ x ∈ np L, coef L i x * c' (τ x)) ^ 2 / e ^ 2
  have EG : 𝔼 τ, G τ ≤ 1 / 2 := by
    simp only [G]; rw [expect_sum_comm]
    calc _ ≤ ∑ _i : Fin b, 1 / (2 * (b : ℝ)) := sum_le_sum fun i _ => by
          have : ∀ τ : Equiv.Perm (Fin N), (∑ x ∈ np L, coef L i x * c' (τ x)) ^ 2 / e ^ 2 = 1 / e ^ 2 * (∑ x ∈ np L, coef L i x * c' (τ x)) ^ 2 := fun τ => by ring
          rw [expect_congr rfl fun τ _ => this τ, ex_mul]
          refine (mul_le_mul_of_nonneg_left (mom i) (by positivity)).trans_eq ?_
          field_simp
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have pt : ∀ τ : Equiv.Perm (Fin N), c0 * (1 - G τ) ≤ 𝔼 π : Fin L.k → Equiv.Perm (Fin b),
      if ∀ i, κ / (2 * b) ≤ Last.lin c (lab L i τ fun p => π p i) then (1 : ℝ) else 0 := fun τ => by
    have G0 : 0 ≤ G τ := sum_nonneg fun _ _ => by positivity
    by_cases hg : ∀ i, |∑ x ∈ np L, coef L i x * c' (τ x)| ≤ e
    · have sq2 : ∑ p, ∑ j, pscore L c τ p j ^ 2 ≤ 1 := by
        have h1 : ∀ p, ∑ j, pscore L c τ p j ^ 2 ≤ ∑ j, c (τ (L.pk (p, j))) ^ 2 := fun p => by
          unfold pscore pmean; rw [sum_center_sq fun j => c (τ (L.pk (p, j)))]
          have : 0 ≤ (∑ i, c (τ (L.pk (p, i)))) ^ 2 / (b : ℝ) := by positivity
          linarith
        refine (sum_le_sum fun p _ => h1 p).trans (le_trans ?_ h2)
        rw [← sum_product', univ_product_univ, ← Equiv.sum_comp τ fun x => c x ^ 2]
        have e : ∑ z : Fin L.k × Fin b, c (τ (L.pk z)) ^ 2 = ∑ x ∈ univ.image L.pk, c (τ x) ^ 2 :=
          (sum_image (f := fun x => c (τ x) ^ 2) L.pk.injective.injOn).symm
        rw [e]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have w := W L.k (pscore L c τ) (2 * γ) (pscore_sum L c τ) sq2 (fun p j => pscore_le L hγ τ p j) (by linarith)
      refine le_trans (by nlinarith) (w.trans (ex_mono fun π => ?_))
      by_cases hh : ∀ i, -e ≤ score (pscore L c τ) fun p => π p i
      · rw [if_pos hh, if_pos]
        intro i
        rw [lin_lab, sh]
        have q1 := hh i
        have q2 := (abs_le.1 (sh1 i)).1
        have q3 := (abs_le.1 (hg i)).1
        have q4 : A / b = 8 * (A / (8 * b)) := by field_simp
        have q5 : e ≤ A / (8 * b) := by rw [he]; gcongr
        have q6 : κ / (2 * b) = 4 * e := by rw [he]; field_simp; ring
        rw [q6, q4]; linarith
      · rw [if_neg hh]; split <;> norm_num
    · push Not at hg
      obtain ⟨i, hi⟩ := hg
      have : 1 ≤ G τ := by
        refine le_trans ?_ (single_le_sum (f := fun i => (∑ x ∈ np L, coef L i x * c' (τ x)) ^ 2 / e ^ 2) (fun _ _ => by positivity) (mem_univ i))
        rw [one_le_div (by positivity), ← sq_abs (∑ x ∈ np L, coef L i x * c' (τ x))]; gcongr
      refine le_trans (by nlinarith) (ex_nonneg fun π => ?_)
      split <;> norm_num
  refine le_trans ?_ (ex_mono pt)
  rw [ex_mul, ex_sub, Fintype.expect_const]; nlinarith

end Locate
