module

public import FixedProof.Packets.Half
public import FixedProof.Packets.DesignVar
public import FixedProof.Packets.Lemma48

@[expose] public section

/-!
# Lemma 49, inequality (16.8)
-/

open Finset LastTools

namespace Packets

section
variable {H κ Λ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ] {r : ℕ} [NeZero r] (S₀ : Finset H)

/-- centred values in a packet -/
noncomputable def Yf (c : Λ → ℝ) (σ : H ⊕ κ × Fin r ≃ Λ) (k : κ) (j : Fin r) : ℝ := c (σ (Sum.inr (k, j))) - (∑ j, c (σ (Sum.inr (k, j)))) / r
/-- coefficients of the special labels -/
noncomputable def bf (r : ℕ) (h : H) : ℝ := (if h ∈ S₀ then 1 else 0) - 1 / r
/-- contribution of the special labels -/
noncomputable def Df (c : Λ → ℝ) (σ : H ⊕ κ × Fin r ≃ Λ) : ℝ := ∑ h, bf S₀ r h * c (σ (Sum.inl h))

variable {c : Λ → ℝ} (σ : H ⊕ κ × Fin r ≃ Λ)

omit [DecidableEq κ] [DecidableEq H] [Fintype H] [Fintype Λ] [DecidableEq Λ] [Fintype κ] in
lemma Yf_sum (k : κ) : ∑ j, Yf c σ k j = 0 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  unfold Yf; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

lemma Yf_abs {γ : ℝ} (hγ : ∀ x, |c x| ≤ γ) (k : κ) (j : Fin r) : |Yf c σ k j| ≤ 2 * γ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have h1 : |(∑ j, c (σ (Sum.inr (k, j)))) / r| ≤ γ := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hr]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hγ _).trans (le_of_eq ?_))
    simp; ring
  unfold Yf; linarith [abs_sub (c (σ (Sum.inr (k, j)))) ((∑ j, c (σ (Sum.inr (k, j)))) / r), hγ (σ (Sum.inr (k, j)))]

lemma row_sum (h0 : ∑ x, c x = 0) (ω : κ → Fin r) : ∑ x ∈ Mod16.row S₀ σ ω, c x = ∑ k, Yf c σ k (ω k) + Df S₀ c σ := by
  have t : ∑ h, c (σ (Sum.inl h)) + ∑ k, ∑ j, c (σ (Sum.inr (k, j))) = 0 := by
    rw [← h0, ← Equiv.sum_comp σ c, Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold Mod16.row
  rw [sum_map, sum_disjSum, sum_image fun _ _ _ _ h => (Prod.mk.inj h).1]
  unfold Yf Df bf
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, ← sum_div, ← mul_sum, Equiv.coe_toEmbedding]
  have : ∑ k, ∑ j, c (σ (Sum.inr (k, j))) = - ∑ h, c (σ (Sum.inl h)) := by linarith
  rw [this]; ring

lemma flip_le (h0 : ∑ x, c x = 0) (ω : κ → Fin r) :
    |Mod16.flip c S₀ σ ω| ≤ if |∑ k, Yf c σ k (ω k)| ≤ |Df S₀ c σ| then 1 else 0 := by
  unfold Mod16.flip; rw [row_sum S₀ σ h0]
  change |(if 0 ≤ ∑ k, Yf c σ k (ω k) + Df S₀ c σ then (1 : ℝ) else 0) - if 0 ≤ ∑ k, Yf c σ k (ω k) then 1 else 0| ≤ _
  generalize ∑ k, Yf c σ k (ω k) = V
  generalize Df S₀ c σ = D
  by_cases h : |V| ≤ |D|
  · rw [ite_eq_left h]; split_ifs <;> norm_num
  · rw [ite_eq_right h]; push Not at h
    have : 0 ≤ V + D ↔ 0 ≤ V := by
      rcases abs_cases V with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases abs_cases D with ⟨a', b'⟩ | ⟨a', b'⟩ <;> constructor <;> intro _ <;> linarith
    simp only [this, sub_self, abs_zero, le_refl]

lemma W_ge {j0 j1 : Fin r} (hj : j0 ≠ j1) (J : Finset κ) :
    Us c (fun k : κ => (Sum.inr (k, j0) : H ⊕ κ × Fin r)) (fun k => Sum.inr (k, j1)) J σ / (2 * r) ≤ ∑ k ∈ J, (∑ j, Yf c σ k j ^ 2) / r := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  unfold Us; rw [sum_div]
  refine sum_le_sum fun k _ => ?_
  have h1 : Yf c σ k j0 ^ 2 + Yf c σ k j1 ^ 2 ≤ ∑ j, Yf c σ k j ^ 2 := by
    rw [← sum_pair hj (f := fun j => Yf c σ k j ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : c (σ (Sum.inr (k, j0))) - c (σ (Sum.inr (k, j1))) = Yf c σ k j0 - Yf c σ k j1 := by unfold Yf; ring
  rw [h2, div_le_div_iff₀ (by positivity) hr]
  nlinarith [sq_nonneg (Yf c σ k j0 + Yf c σ k j1)]

/-- one half, pointwise in the design -/
lemma half_le (h0 : ∑ x, c x = 0) {γ : ℝ} (hγ : ∀ x, |c x| ≤ γ) {j0 j1 : Fin r} (hj : j0 ≠ j1) (I : Finset κ) {n : ℝ} (hn : 8 ≤ n)
    (hm : n ≤ 4 * r * (Iᶜ).card) :
    (um fun ω => cm I (Mod16.flip c S₀ σ) ω ^ 2) ≤ 16 * r ^ 2 * (Df S₀ c σ ^ 2 + 25 * γ ^ 2) +
      4 / (2 * (Iᶜ).card / (n - 1)) ^ 2 *
        (Us c (fun k : κ => (Sum.inr (k, j0) : H ⊕ κ × Fin r)) (fun k => Sum.inr (k, j1)) Iᶜ σ - 2 * (Iᶜ).card / (n - 1)) ^ 2 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  set m : ℝ := ((Iᶜ).card : ℝ)
  set U := Us c (fun k : κ => (Sum.inr (k, j0) : H ⊕ κ × Fin r)) (fun k => Sum.inr (k, j1)) Iᶜ σ with hU
  have n1 : 0 < n - 1 := by linarith
  have m0 : 0 < m := by
    by_contra h; push Not at h
    have : 4 * r * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  set μ := 2 * m / (n - 1) with hμ
  have μ0 : 0 < μ := by positivity
  have hf := flip_le (c := c) S₀ σ h0
  have a1 : 0 ≤ 16 * (r : ℝ) ^ 2 * (Df S₀ c σ ^ 2 + 25 * γ ^ 2) := by positivity
  have a2 : 0 ≤ 4 / μ ^ 2 * (U - μ) ^ 2 := by positivity
  rcases le_total (μ / 2) U with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right a2)
    have w1 : 1 / (8 * (r : ℝ) ^ 2) ≤ ∑ k ∈ Iᶜ, (∑ j, Yf c σ k j ^ 2) / r := by
      refine le_trans ?_ (W_ge σ hj Iᶜ)
      rw [← hU]
      have : 1 / (4 * (r : ℝ)) ≤ U := by
        refine le_trans ?_ h
        rw [hμ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc 1 / (8 * (r : ℝ) ^ 2) = 1 / (4 * r) / (2 * r) := by field_simp; ring
        _ ≤ _ := by gcongr
    have p : ∀ ω, cm I (Mod16.flip c S₀ σ) ω ^ 2 ≤ 16 * r ^ 2 * (Df S₀ c σ ^ 2 + 25 * γ ^ 2) := fun ω => by
      have := cm_ball I (Yf_sum σ) (Yf_abs σ hγ) (Δ := Df S₀ c σ) (by positivity) w1 hf ω
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) this 2).trans ?_
      rw [div_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, div_one]
      have q := sq_two |Df S₀ c σ| (5 * γ)
      rw [sq_abs] at q
      calc _ ≤ (2 * Df S₀ c σ ^ 2 + 2 * (5 * γ) ^ 2) * (8 * r ^ 2) := by gcongr
        _ = _ := by ring
    exact (World.um_mono p).trans (le_of_eq (um_one _))
  · refine le_trans ?_ (le_add_of_nonneg_left a1)
    have p : ∀ ω, cm I (Mod16.flip c S₀ σ) ω ^ 2 ≤ 1 := fun ω => by
      rw [sq_le_one_iff_abs_le_one]
      refine (World.um_abs _).trans ((World.um_mono (g := fun _ => 1) fun η => ?_).trans (le_of_eq (um_one _)))
      refine (hf _).trans ?_; split_ifs <;> norm_num
    refine ((World.um_mono p).trans (le_of_eq (um_one _))).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

lemma degOne_flip_one (h0 : ∑ x, c x = 0) : degOne (Mod16.flip c S₀ σ) ≤ 1 := by
  refine (degOne_le _).trans ((World.um_mono (g := fun _ => 1) fun ω => ?_).trans (le_of_eq (um_one _)))
  rw [sq_le_one_iff_abs_le_one]
  refine (flip_le S₀ σ h0 _).trans ?_; split_ifs <;> norm_num

omit σ in
/-- one half in the mean -/
lemma half_mean [Nonempty (H ⊕ κ × Fin r ≃ Λ)] (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x, |c x| ≤ γ) (hr : 2 ≤ r) (I : Finset κ)
    (hn : 8 ≤ Fintype.card (H ⊕ κ × Fin r)) (hm : (Fintype.card (H ⊕ κ × Fin r) : ℝ) ≤ 4 * r * (Iᶜ).card) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => um fun ω => cm I (Mod16.flip c S₀ σ) ω ^ 2) ≤
      500 * r ^ 2 * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r) + γ ^ 2) := by
  have hn' : (8 : ℝ) ≤ Fintype.card (H ⊕ κ × Fin r) := by exact_mod_cast hn
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hj : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp
  refine (mm_mono fun σ => half_le S₀ σ h0 hγ hj I hn' hm).trans ?_
  have hab : Function.Injective (Sum.elim (fun k : κ => (Sum.inr (k, ⟨0, by omega⟩) : H ⊕ κ × Fin r)) fun k => Sum.inr (k, ⟨1, by omega⟩)) := by
    rintro (k | k) (l | l) h <;> simp at h ⊢ <;> exact h
  have v := var_Us h0 h1 hγ hn hab Iᶜ
  have bb : ∀ h : H, |bf S₀ r h| ≤ 1 := fun h => by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 < 1 / (r : ℝ) := by positivity
    unfold bf; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have d := mean_few (Λ := Λ) h0 h1 (by omega) (i := (Sum.inl : H → H ⊕ κ × Fin r)) Sum.inl_injective bb
  have e : ∀ σ : H ⊕ κ × Fin r ≃ Λ, 16 * (r : ℝ) ^ 2 * (Df S₀ c σ ^ 2 + 25 * γ ^ 2) = 16 * r ^ 2 * Df S₀ c σ ^ 2 + 400 * r ^ 2 * γ ^ 2 := fun σ => by ring
  rw [mm_add]
  simp only [e]; rw [mm_add, mm_const, mm_mul, mm_mul]
  change Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Df S₀ c σ ^ 2) ≤ _ at d
  set n : ℝ := (Fintype.card (H ⊕ κ × Fin r) : ℝ)
  set m : ℝ := ((Iᶜ).card : ℝ)
  set s : ℝ := (Fintype.card H : ℝ)
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have n1 : 0 < n - 1 := by linarith
  have m0 : 0 < m := by
    by_contra h; push Not at h
    have : 4 * r * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have d' : s / (n - 1) ≤ 2 * (s / n) := by
    rw [mul_div_assoc', div_le_div_iff₀ n1 (by linarith)]; nlinarith
  have v' : 4 / (2 * m / (n - 1)) ^ 2 * ((2 * m / (n - 1)) ^ 2 * (8 / n) + 8 * γ ^ 2 * m / (n - 1)) ≤ 32 / n + 32 * r * γ ^ 2 := by
    have e1 : 4 / (2 * m / (n - 1)) ^ 2 * ((2 * m / (n - 1)) ^ 2 * (8 / n) + 8 * γ ^ 2 * m / (n - 1)) = 32 / n + 8 * γ ^ 2 * ((n - 1) / m) := by
      have : n - 1 ≠ 0 := n1.ne'
      have : n ≠ 0 := by linarith
      field_simp; ring
    have e2 : (n - 1) / m ≤ 4 * r := by rw [div_le_iff₀ m0]; linarith
    rw [e1]
    calc _ ≤ 32 / n + 8 * γ ^ 2 * (4 * r) := by gcongr
      _ = _ := by ring
  have z1 := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 4 / (2 * m / (n - 1)) ^ 2)
  have z2 := mul_le_mul_of_nonneg_left (d.trans d') (by positivity : 0 ≤ 16 * (r : ℝ) ^ 2)
  have r4 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
  have r2 : (r : ℝ) * 2 ≤ r ^ 2 := by nlinarith
  have i0 : 0 ≤ 1 / n := by positivity
  have g0 := sq_nonneg γ
  have sn : 0 ≤ s / n := by positivity
  have f1 := mul_le_mul_of_nonneg_right r4 i0
  have f2 := mul_le_mul_of_nonneg_right r2 g0
  have f3 := mul_nonneg (sq_nonneg (r : ℝ)) sn
  have f4 := mul_nonneg (sq_nonneg (r : ℝ)) g0
  have f5 : 32 / n = 32 * (1 / n) := by ring
  have f6 : 500 * (r : ℝ) ^ 2 * ((s + 1) / n + γ ^ 2) = 500 * (r ^ 2 * (s / n)) + 500 * (r ^ 2 * (1 / n)) + 500 * (r ^ 2 * γ ^ 2) := by ring
  rw [f6]
  rw [f5] at v'
  linarith

omit σ in
/-- **Lemma 49, (16.8)** -/
theorem lemma49b (hr : 2 ≤ r) (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x, |c x| ≤ γ) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => Mod16.P₁ (Mod16.flip c S₀ σ) ω ^ 2) ≤
      1000 * r ^ 2 * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r) + γ ^ 2) := by
  simp only [P1_degOne]
  rcases isEmpty_or_nonempty (H ⊕ κ × Fin r ≃ Λ) with he | he
  · have : Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => degOne (Mod16.flip c S₀ σ)) = 0 := by unfold Mod16.mean; simp
    rw [this]; positivity
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have cn : Fintype.card (H ⊕ κ × Fin r) = Fintype.card H + Fintype.card κ * r := by simp
  have npos : 0 < Fintype.card (H ⊕ κ × Fin r) := by
    obtain ⟨σ⟩ := he
    rw [Fintype.card_congr σ, Fintype.card_pos_iff]
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  have npos' : (0 : ℝ) < Fintype.card (H ⊕ κ × Fin r) := by exact_mod_cast npos
  have g0 := sq_nonneg γ
  have s0 : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
  have triv : (Fintype.card (H ⊕ κ × Fin r) : ℝ) ≤ 1000 * r ^ 2 * (Fintype.card H + 1) →
      Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => degOne (Mod16.flip c S₀ σ)) ≤
        1000 * r ^ 2 * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r) + γ ^ 2) := fun h => by
    refine (mm_mono fun σ => degOne_flip_one S₀ σ h0).trans ?_
    rw [mm_const, mul_add, mul_div_assoc']
    have : 1 ≤ 1000 * (r : ℝ) ^ 2 * (Fintype.card H + 1) / Fintype.card (H ⊕ κ × Fin r) := by rw [le_div_iff₀ npos', one_mul]; exact h
    have : 0 ≤ 1000 * (r : ℝ) ^ 2 * γ ^ 2 := by positivity
    linarith
  have r4 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
  rcases le_total (Fintype.card (H ⊕ κ × Fin r) : ℝ) (12 * (Fintype.card H + 1)) with hs | hs
  · exact triv (hs.trans (by nlinarith))
  rcases le_total (Fintype.card (H ⊕ κ × Fin r) : ℝ) (16 * r) with hs2 | hs2
  · exact triv (hs2.trans (by nlinarith))
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset κ)) (n := Fintype.card κ / 2) (by rw [card_univ]; omega)
  have hIc : (Iᶜ).card = Fintype.card κ - Fintype.card κ / 2 := by rw [card_compl, hI]
  have cn' : (Fintype.card (H ⊕ κ × Fin r) : ℝ) = Fintype.card H + Fintype.card κ * r := by exact_mod_cast cn
  have n8 : 8 ≤ Fintype.card (H ⊕ κ × Fin r) := by
    have : (8 : ℝ) ≤ Fintype.card (H ⊕ κ × Fin r) := by linarith
    exact_mod_cast this
  have big : ∀ J : Finset κ, Fintype.card κ ≤ 2 * J.card + 1 → (Fintype.card (H ⊕ κ × Fin r) : ℝ) ≤ 4 * r * J.card := fun J hJ => by
    have h2 : (Fintype.card κ : ℝ) ≤ 2 * J.card + 1 := by exact_mod_cast hJ
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ r)
    linarith
  have m1 := half_mean (κ := κ) S₀ h0 h1 hγ hr I n8 (big _ (by omega))
  have m2 := half_mean (κ := κ) S₀ h0 h1 hγ hr Iᶜ n8 (big _ (by rw [compl_compl]; omega))
  refine (mm_mono fun σ => degOne_half I (Mod16.flip c S₀ σ)).trans ?_
  rw [mm_add]; linarith
end
end Packets
