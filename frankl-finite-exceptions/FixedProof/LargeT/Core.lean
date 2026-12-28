module

public import FixedProof.LargeT.Third
public import FixedProof.LargeT.Equal

@[expose] public section

open Finset
namespace LargeT

/-- a shifted family at least as large as every ball of Frankl type is one of these balls -/
theorem shifted_ball (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ F : Finset (Finset ℕ), Rows n t d (fun _ : Fin r => F) →
    (∀ m, Out n m F) → (∀ K, t + r * K ≤ n → (ball n d (t + r * K) K).card ≤ F.card) →
    ∃ K, t + r * K ≤ n ∧ K + 1 ≤ d ∧ d - K ≤ n - (t + r * K) ∧ F = ball n d (t + r * K) K := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩
  obtain ⟨C₁, p1, h1⟩ := equal_caps r hr hc
  obtain ⟨C₂, p2, h2⟩ := caps r hr hc
  obtain ⟨C₃, p3, h3⟩ := ball_cor r hc
  have hM : 0 < (1 + 4 / c) * C₂ := by positivity
  obtain ⟨ε, hε, ⟨⟨⟨⟨⟨T₁, e1⟩, T₂, e2⟩, T₃, e3⟩, T₄, e4⟩, T₅, e5⟩, k1⟩ :=
    (((((h1.and (h2.scale p1)).and ((h3.scale p2).scale p1)).and (((prop17 r hr hc).scale hM).scale p1)).and
      (((good_prob r hc).scale hM).scale p1)).and (Sm.lin (C₂ * C₁) (show 0 < c / 16 by positivity))).get
  obtain ⟨e, he⟩ : ∃ e, e = C₂ * (C₁ * ε) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have ec : e ≤ c / 16 := by rw [he, ← mul_assoc]; exact k1
  have eκ : (1 + 4 / c) * C₂ * (C₁ * ε) = e + 4 / c * e := by rw [he]; ring
  rw [← he] at e2 e3
  rw [eκ] at e4 e5
  refine ⟨T₁ + T₂ + T₃ + T₄ + T₅, fun n t d ρ a b w P ht F hF hO hbig => ?_⟩
  have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have hr0 : 0 < r := by omega
  obtain ⟨K₀, k0, hK₀⟩ := e1 n t d ρ a b w P (by omega)
  have hprod : (1 - C₁ * ε) * (Om r n t d : ℝ) ≤ ∏ _i : Fin r, (F.card : ℝ) := by
    rw [prod_const, card_univ, Fintype.card_fin]
    exact hK₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hbig K₀ k0)) _)
  obtain ⟨m, K, hmn, hm, hK, hsum, -, hdd⟩ := e2 n t d ρ a b w P (by omega) (fun _ => F) hF hprod
  have cor := fun i => e3 n t d ρ a b w P (by omega) m (K i) hm (hK i)
  have hc4 : 0 < c / 4 := by positivity
  have heq : ∀ i j, ¬ K i < K j := fun i j hij => by
    obtain ⟨-, -, B0, -, B1, -, -⟩ := cor i
    have d1 := card_le_dd (ball n d m (K j)) F
    have d2 := card_le_dd F (ball n d m (K i))
    rw [dd_comm] at d1
    have h4 := hdd i; have h5 := hdd j
    have h6 : ((ball n d m (K i + 1)).card : ℝ) ≤ (ball n d m (K j)).card := by exact_mod_cast ball_mono n d m hij
    have h7 : (1 - e) * ((1 + c / 4) * ((ball n d m (K i)).card : ℝ)) ≤ (1 + e) * (ball n d m (K i)).card := by
      calc _ ≤ (1 - e) * ((ball n d m (K j)).card : ℝ) := mul_le_mul_of_nonneg_left (B1.trans h6) (by linarith)
        _ ≤ _ := by linarith
    have h8 : 0 < (1 - e) * (1 + c / 4) - (1 + e) := by nlinarith
    have := mul_pos h8 B0
    linarith
  let i₀ : Fin r := ⟨0, hr0⟩
  have hall : ∀ i, K i = K i₀ := fun i => le_antisymm (not_lt.mp (heq i₀ i)) (not_lt.mp (heq i i₀))
  have hmK : m = t + r * K i₀ := by
    rw [← hsum, sum_congr rfl fun i _ => hall i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, add_comm]
  have hm' : |(m:ℝ) - w| ≤ (e + 4 / c * e) * t := hm.trans (by
    have : 0 ≤ 4 / c * e * t := by positivity
    linarith)
  obtain ⟨-, g1, g2, -⟩ := e5 n t d ρ a b w P (by omega) m (K i₀) hmK hm'
  refine ⟨K i₀, by omega, g1, by rwa [← hmK], ?_⟩
  rw [← hmK]
  refine e4 n t d ρ a b w P (by omega) m (K i₀) hmK hm' F hF (hO m) (by rw [hmK]; exact hbig _ (by omega)) ?_
  have h4 := hdd i₀
  have h5 : (((layer n d m (K i₀)).filter fun A => A ∉ F).card : ℝ) ≤ (ball n d m (K i₀) \ F).card :=
    Nat.cast_le.mpr (card_le_card fun A hA => mem_sdiff.mpr ⟨layer_sub (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩)
  have h6 : ((ball n d m (K i₀) \ F).card : ℝ) ≤ dd F (ball n d m (K i₀)) := by
    unfold dd; have : (0:ℝ) ≤ (F \ ball n d m (K i₀)).card := Nat.cast_nonneg _
    linarith
  obtain ⟨-, -, -, h7, -⟩ := cor i₀
  have h8 : ((ball n d m (K i₀)).card : ℝ) ≤ 4 / c * (layer n d m (K i₀)).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have h9 : (0:ℝ) ≤ (layer n d m (K i₀)).card := Nat.cast_nonneg _
  calc _ ≤ e * ((ball n d m (K i₀)).card : ℝ) := h5.trans (h6.trans h4)
    _ ≤ e * (4 / c * (layer n d m (K i₀)).card) := mul_le_mul_of_nonneg_left h8 e0.le
    _ ≤ _ := by have := mul_nonneg e0.le h9; linarith

end LargeT
