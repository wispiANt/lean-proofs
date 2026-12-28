module

public import FixedProof.Corner.MainMiss
public import FixedProof.Corner.MainCheap

@[expose] public section

/-! Lemma 18: the width is `t + r K` and every row contains almost all sets of rank `K`. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

/-- from the template to the row -/
theorem to_row {y : Nd r} (hy : P.Ok y) (hD : y.D ≤ P.d + P.h) (i : Fin r) {K : ℕ} (hK : |P.XX y i - K| ≤ 1 / 4)
    {D : Finset (Finset ℕ)} {θ : ℝ} (hθ : θ ≤ 1 / 2) (hθ0 : 0 ≤ θ) (hd : dd D (lift P.n P.d y.m (y.S i)) ≤ θ * P.h * D.card) :
    (((layer P.n P.d y.m K).filter fun A => A ∉ D).card : ℝ) ≤
      ((1 - prop y.m (y.S i) K) + 7 * θ) * (layer P.n P.d y.m K).card := by
  classical
  have hw := E.win_self hy
  have hwd : P.Win y.m P.d := E.win_d hw.1
  have hmn := E.win_le hw
  have hh := E.N.h0
  have ett := E.ett
  obtain ⟨k1, k2⟩ := abs_le.mp hK
  obtain ⟨k3, k4⟩ := abs_le.mp (hy.rX i)
  have hX : P.Rk y.m (P.XX y i) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hKR : P.Rk y.m K := abs_le.mpr ⟨by linarith, by linarith⟩
  have hKR' : P.Rk y.m (K + 1 / 4) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hKd : K ≤ P.d := by
    have h1 := (E.x_le hwd).1
    have h3 := (E.room hwd).2.1
    have : (K:ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  have hsub := hy.tm.sub i
  have hsz : ∀ I ∈ y.S i, (I.card : ℝ) ≤ P.x y.m + 2 * P.et * P.t := fun I hI => by linarith [hy.size i I hI]
  have hsd : ∀ I ∈ y.S i, I.card ≤ P.d := fun I hI => by
    have h1 := hsz I hI
    have h2 := (E.x_le hwd).1
    have h3 := (E.room hwd).2.1
    have : (I.card : ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (layer P.n P.d y.m K).card := ⟨_, rfl⟩
  have hWd : P.W y.m P.d K = Λ := by
    rw [hΛ, card_layer hmn hKd]; unfold Dat.W
    rw [← Nat.cast_sub hKd, gb_nat, gb_nat]; push_cast; rfl
  have hDd : |y.D - P.d| ≤ P.h := by rw [abs_of_nonneg (by linarith [hy.D0])]; linarith
  have hdD : |(P.d:ℝ) - y.D| ≤ P.h := by rw [abs_sub_comm]; exact hDd
  have hΛ0 : 0 < Λ := hWd ▸ E.K.Wpos hwd hKR
  -- the size of the lift
  have m1 := E.mass_DD hwd hw hdD hX (by linarith) hsub hsz
  rw [mass_card P hmn hsub hsd, ← P.F_rad (m := y.m) (D := y.D) (M := P.mass y.m y.D (y.S i)) (by
    change |P.XX y i - _| ≤ _
    exact (hy.rX i).trans (by have := mul_nonneg E.N.et0.le P.t0.le; linarith))] at m1
  change _ ≤ 2 * P.F y.m y.D (P.XX y i) + _ at m1
  have Ls := E.L_small
  have L4 := E.N.L_ge
  have f1 : P.F y.m y.D (P.XX y i) ≤ 2 * P.F y.m y.D K := by
    refine (E.F_le hw hX hKR' (by linarith)).trans ?_
    have h4 := (E.growth hw hKR hKR' (by linarith)).2
    rw [add_sub_cancel_left] at h4
    refine h4.trans ?_
    have h5 : Real.exp (2 * P.L * (1 / 4)) ≤ 2 := by
      have h7 := Real.add_one_le_exp (-(2 * P.L * (1 / 4)))
      have h8 : Real.exp (2 * P.L * (1 / 4)) * Real.exp (-(2 * P.L * (1 / 4))) = 1 := by rw [← Real.exp_add]; simp
      have h9 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.exp (-(2 * P.L * (1 / 4))) by linarith) (Real.exp_pos (2 * P.L * (1 / 4))).le
      linarith
    have := mul_le_mul_of_nonneg_left h5 (E.Fpos hw hKR).le
    linarith
  have f2 : P.h * P.F y.m y.D K ≤ 0.6 * Λ := by
    have h1 := (E.W_LF hw hKR).2
    have h2 := E.W_DD hw hwd hDd hKR
    rw [hWd] at h2
    have h3 := mul_le_mul_of_nonneg_right L4 (E.Fpos hw hKR).le
    linarith
  have f3 : P.W y.m P.d (P.XX y i) ≤ 2 * Λ := by
    have h1 := (abs_le.mp (E.K.near hwd hwd (Or.inl rfl) le_rfl (by linarith) hKR (hK.trans (by norm_num)))).2
    have W0 := E.K.Wpos hwd hKR
    rw [sub_le_iff_le_add, div_le_iff₀ W0, hWd] at h1
    have := mul_le_mul_of_nonneg_right E.Ce' hΛ0.le
    linarith
  have hh1 : P.h ≤ 1 / 100 := E.N.hle.trans E.N.d1
  have hlift : P.h * (lift P.n P.d y.m (y.S i)).card ≤ 2.5 * Λ := by
    have h1 := mul_le_mul_of_nonneg_left m1 hh.le
    have h2 := mul_le_mul_of_nonneg_left f1 hh.le
    have h3 : P.h * (P.chi * P.W y.m P.d (P.XX y i)) ≤ 1 / 100 * (1 / 100 * (2 * Λ)) := by
      have := E.K.Wpos hwd hX; have := E.N.chi0
      exact mul_le_mul hh1 (mul_le_mul E.N.chi1 f3 (by positivity) (by norm_num)) (by positivity) (by norm_num)
    linarith
  -- the size of the row
  have c1 : (D.card : ℝ) ≤ (D \ lift P.n P.d y.m (y.S i)).card + (lift P.n P.d y.m (y.S i)).card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := D) (t := lift P.n P.d y.m (y.S i)))
  unfold dd at hd
  have c2 : (0:ℝ) ≤ (D \ lift P.n P.d y.m (y.S i)).card := Nat.cast_nonneg _
  have c3 : (0:ℝ) ≤ (lift P.n P.d y.m (y.S i) \ D).card := Nat.cast_nonneg _
  have c4 : θ * P.h * D.card ≤ 1 / 2 * 1 * D.card := by gcongr; linarith
  have c5 : P.h * D.card ≤ 5 * Λ := by
    have := mul_le_mul_of_nonneg_left (show (D.card : ℝ) ≤ 2 * (lift P.n P.d y.m (y.S i)).card by linarith) hh.le
    linarith
  have c6 : ((lift P.n P.d y.m (y.S i) \ D).card : ℝ) ≤ 7 * θ * Λ := by
    have := mul_le_mul_of_nonneg_left c5 hθ0
    have := mul_nonneg hθ0 hΛ0.le
    linarith
  -- the layer
  have l1 := layer_lift hmn hsub hKd (fun _ => True) fun _ => Iff.rfl
  simp only [filter_true] at l1
  have l2 : ((((lift P.n P.d y.m (y.S i)).filter fun A => sz y.m A = K).card : ℕ) : ℝ) = prop y.m (y.S i) K * Λ := by
    rw [l1, hΛ, card_layer hmn hKd]
    push_cast
    rw [← prop_card hsub K]; ring
  have l3 : (layer P.n P.d y.m K).filter (fun A => A ∉ D) ⊆
      ((layer P.n P.d y.m K) \ ((lift P.n P.d y.m (y.S i)).filter fun A => sz y.m A = K)) ∪ (lift P.n P.d y.m (y.S i) \ D) := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    by_cases h3 : A ∈ lift P.n P.d y.m (y.S i)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h3, h2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, fun h => h3 (mem_filter.mp h).1⟩)
  have l4 : ((lift P.n P.d y.m (y.S i)).filter fun A => sz y.m A = K) ⊆ layer P.n P.d y.m K := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    exact mem_layer.mpr ⟨(mem_lift.mp h1).1, h2⟩
  have l5 := (card_le_card l3).trans (card_union_le _ _)
  have l5 : (((layer P.n P.d y.m K).filter fun A => A ∉ D).card : ℝ) ≤
      ((layer P.n P.d y.m K) \ ((lift P.n P.d y.m (y.S i)).filter fun A => sz y.m A = K)).card + (lift P.n P.d y.m (y.S i) \ D).card := by
    exact_mod_cast l5
  have l6 : ((((layer P.n P.d y.m K) \ ((lift P.n P.d y.m (y.S i)).filter fun A => sz y.m A = K)).card : ℕ) : ℝ) = Λ - prop y.m (y.S i) K * Λ := by
    rw [← l2, hΛ, eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_eq_card l4
  rw [l6] at l5
  rw [← hΛ]
  linarith

end Env

set_option maxHeartbeats 1600000 in
/-- **Lemma 18** -/
theorem full_rank (r : ℕ) (hr : 3 ≤ r) {ζ : ℝ} (hζ : 0 < ζ) : Ev r fun P =>
    ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D → ∏ i, (D i).card = Om r P.n P.t P.d →
      ∃ m K : ℕ, m = P.t + r * K ∧ |(m : ℝ) - P.w| ≤ P.et * P.w ∧ m ≤ P.n ∧
        ∀ i, (((layer P.n P.d m K).filter fun A => A ∉ D i).card : ℝ) ≤ ζ * (layer P.n P.d m K).card := by
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨κ, C₁₀, hκ, hκ1, hC₁₀, hch⟩ := cheap r hr
  have hC0 : 0 < C := by linarith
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (1 / (8 * (r:ℝ))) (ζ / (56 * C)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ 1 / (8 * r) := hθ ▸ min_le_left _ _
  have hθ2 : 56 * (C * θ) ≤ ζ := by
    have : θ ≤ ζ / (56 * C) := hθ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hθ24 : 24 * θ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hθ1
    have := mul_le_mul_of_nonneg_left (show (24:ℝ) ≤ 8 * r by linarith) hθ0.le
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * r * C * C₁₀ := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a : ℕ, 1 ≤ a ∧ 8 * r * G ≤ a ∧ 8 * G / ζ ≤ a :=
    ⟨⌈8 * r * G⌉₊ + ⌈8 * G / ζ⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (8 * r * G), Nat.cast_nonneg (α := ℝ) ⌈8 * G / ζ⌉₊],
      by push_cast; linarith [Nat.le_ceil (8 * G / ζ), Nat.cast_nonneg (α := ℝ) ⌈8 * r * G⌉₊]⟩
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
  obtain ⟨Θ₀, hΘ₀⟩ : ∃ Θ₀, Θ₀ = 2 * r * ((2 * r) ^ a * C₁₀) + r * C := ⟨_, rfl⟩
  have hΘ₀0 : 0 < Θ₀ := by rw [hΘ₀]; positivity
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = a * (3 * Θ₀ + 2 * C) + Θ₀ + 2 * C + C * (r * C) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = C * (r * C + a * (3 * Θ₀ + 2 * C) + Θ₀ + C + 1) + 4 * r * a := ⟨_, rfl⟩
  obtain ⟨δ, hδ0, -, hδ⟩ := deltas [10000 * r * C, 1000 * r * Θ₀, 8 * r * S₁, 8 * S₂ / ζ, a]
  have hd1 := hδ (10000 * r * C) (by simp)
  have hd2 := hδ (1000 * r * Θ₀) (by simp)
  have hd3 := hδ (8 * r * S₁) (by simp)
  have hd4 := hδ (8 * S₂ / ζ) (by simp)
  have hd5 := hδ a (by simp)
  clear hδ
  have hd1' : 1000 * r * C * δ ≤ 1 := by have : 0 ≤ r * C * δ := by positivity
                                         linarith
  refine ((henv δ hδ0 hd1').and (hch θ hθ0 a)).imp fun P ⟨E, hch⟩ D hD hO => ?_
  obtain ⟨y, k, Hy⟩ : ∃ y k, a ≤ k ∧ P.cost κ k y + P.w ^ 100 * P.bad κ k y ≤ C₁₀ * P.h / P.w ∧ Cheap κ C₁₀ θ a P D y := by
    obtain ⟨y, hy⟩ := hch D hD hO
    obtain ⟨k, h1, h2⟩ := hy.cost
    exact ⟨y, k, h1, h2, hy⟩
  obtain ⟨hak, hcost, Hy⟩ := Hy
  have N := E.N
  have w0 := N.w0; have h0 := N.h0
  have hw1 : 1 ≤ P.w := by linarith [N.w100]
  have hδ1 := N.d1
  have h1δ : 1 / P.w ≤ δ := by rw [div_le_iff₀ w0]; exact N.w1
  have hinv : 0 < 1 / P.w := by positivity
  have hχ0 := N.chi0
  have hχw : P.w * P.chi ≤ 1 / P.w := by
    have h1 := N.chi_le 2 (by norm_num)
    calc P.w * P.chi ≤ P.w * (P.w ^ 2)⁻¹ := by gcongr
      _ = 1 / P.w := by field_simp
  have hχ : P.chi ≤ 1 / P.w := by
    have : 1 * P.chi ≤ P.w * P.chi := by gcongr
    linarith
  have hV : 0 < P.w ^ 100 := by positivity
  obtain ⟨Ē, hĒ⟩ : ∃ Ē, Ē = C₁₀ * P.h / P.w := ⟨_, rfl⟩
  rw [← hĒ] at hcost
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = Θ₀ * (1 / P.w) := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have hΘδ : Θ ≤ Θ₀ * δ := by rw [hΘ]; gcongr
  have hCχ : C * P.chi ≤ C * (1 / P.w) := by gcongr
  have cΘ : 2 * r / P.h * ((2 * r) ^ a * Ē) + r * (C * P.chi) ≤ Θ := by
    have h1 : 2 * r / P.h * ((2 * r) ^ a * Ē) = 2 * r * ((2 * r) ^ a * C₁₀) * (1 / P.w) := by rw [hĒ]; field_simp
    have h2 : r * (C * P.chi) ≤ r * (C * (1 / P.w)) := by gcongr
    rw [h1, hΘ, hΘ₀]; linarith
  have cΘ1 : 1000 * r * Θ ≤ 1 := by
    have : 1000 * r * Θ ≤ 1000 * r * (Θ₀ * δ) := by gcongr
    linarith
  have cV : (2 * r) ^ a * Ē < P.w ^ 100 := by
    have h1 : (2 * r) ^ a * Ē ≤ Θ := by
      refine le_trans ?_ cΘ
      have h2 : 1 ≤ 2 * r / P.h := by rw [le_div_iff₀ h0]; linarith [N.hle]
      have h3 : 0 ≤ (2 * r) ^ a * Ē := by rw [hĒ]; positivity
      have h4 : 0 ≤ r * (C * P.chi) := by positivity
      linarith [le_mul_of_one_le_left h3 h2]
    have h2 : Θ < 1 := by
      have := mul_le_mul_of_nonneg_right (show (3000:ℝ) ≤ 1000 * r by linarith) hΘ0
      linarith
    linarith [one_le_pow₀ hw1 (n := 100)]
  have hd1'' : 10000 * r * (C * δ) ≤ 1 := by linarith
  have act : ∀ {K : Fin r → ℕ} {j : ℕ} {x : Nd r} {K' : Fin r → ℕ}, Desc P κ y K j x K' → j < a →
      P.Ok x ∧ 1 / 2 ≤ P.pp x ∧ ∀ l, |1 - P.ll x l| ≤ Θ := fun h hj => by
    have h1 := E.desc_ok hV hak hcost cV h hj.le
    have h2 := E.desc_act hκ.le hκ1 hd1'' hV hak hcost cV Hy.p cΘ cΘ1 h hj.le
    exact ⟨h1.1, h2.1, h2.2 hj⟩
  have hy : P.Ok y := (act (K := fun _ => 0) .zero ha1).1
  -- the width
  have hsmall : a * (3 * Θ + 2 * (C * P.chi)) + Θ + 2 * (C * P.chi) + C * P.w * (r * (C * P.chi)) ≤ S₁ * δ := by
    have h1 : (a:ℝ) * (3 * Θ + 2 * (C * P.chi)) ≤ a * (3 * (Θ₀ * δ) + 2 * (C * δ)) := by
      gcongr; exact hχ.trans h1δ
    have h2 : C * P.chi ≤ C * δ := by gcongr; exact hχ.trans h1δ
    have h3 : C * P.w * (r * (C * P.chi)) ≤ C * (r * C) * δ := by
      calc _ = C * (r * C) * (P.w * P.chi) := by ring
        _ ≤ _ := by gcongr; exact hχw.trans h1δ
    rw [hS₁]; linarith
  have hS1r : S₁ * δ ≤ 1 / (8 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hGa : C * P.w * (2 * r / P.h * (Ē / a)) = G / a := by rw [hĒ, hG]; field_simp
  have hGr : G / a ≤ 1 / (8 * r) := by rw [div_le_div_iff₀ ha0 (by positivity)]; linarith
  have h8 : 1 / (r:ℝ) = 8 * (1 / (8 * r)) := by field_simp
  have int : ∀ l, ∃ q : ℤ, (q:ℝ) = P.x y.m := fun l => by
    obtain ⟨q, hq⟩ := E.near_int hκ.le hκ1 hV hak ha1 hcost cV (fun h hj => act h hj) l
    rw [hGa] at hq
    have h1 := Hy.X l
    have h2 : |(q:ℝ) - P.x y.m| < 1 / r := by
      have h3 := abs_sub_le (q:ℝ) (P.XX y l) (P.x y.m)
      rw [abs_sub_comm (q:ℝ) (P.XX y l)] at h3
      have : 0 < 1 / (8 * (r:ℝ)) := by positivity
      linarith
    refine ⟨q, ?_⟩
    have e : (q:ℝ) - P.x y.m = ((r * q - (y.m - P.t) : ℤ) : ℝ) / r := by
      unfold Dat.x; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hr0, div_lt_div_iff_of_pos_right hr0, ← Int.cast_abs] at h2
    have h4 : (r * q - (y.m - P.t) : ℤ) = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
    rw [h4] at e
    simp at e
    linarith
  obtain ⟨q, hq⟩ := int ⟨0, by omega⟩
  have hwin := E.win_self hy
  have hx := E.tx hwin (E.Rk_x y.m)
  have q0 : 0 ≤ q := by
    have h2 : 0 ≤ P.et * P.t := mul_nonneg N.et0.le P.t0.le
    have : (0:ℝ) ≤ q := by rw [hq]; linarith [P.t0]
    exact_mod_cast this
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le q0
  have hKx : (K:ℝ) = P.x y.m := by exact_mod_cast hq
  have hm : y.m = P.t + r * K := by
    have h1 : (y.m:ℝ) = P.t + r * K := by rw [hKx]; unfold Dat.x; field_simp; ring
    exact_mod_cast h1
  have haK : a ≤ K := by
    have h1 := N.et_t
    have h2 : 0 < P.et * P.t := mul_pos N.et0 P.t0
    have h3 := mul_le_mul_of_nonneg_right hd5 h2.le
    have h4 := mul_le_mul_of_nonneg_left h1 ha0.le
    have : (a:ℝ) ≤ K := by rw [hKx]; linarith [P.t0]
    exact_mod_cast this
  refine ⟨y.m, K, hm, hy.wm, E.win_le hwin, fun l => ?_⟩
  -- the missing sets
  have hXK : ∀ l, |P.XX y l - K| ≤ θ := fun l => by rw [hKx]; exact Hy.X l
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = θ + a * (3 * Θ + 2 * (C * P.chi)) := ⟨_, rfl⟩
  have hCχ0 : 0 ≤ C * P.chi := by positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h8r : 1 / (8 * (r:ℝ)) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hCw0 : 0 ≤ C * P.w * (r * (C * P.chi)) := by positivity
  have hρ1 : ρ + Θ + C * P.chi ≤ 1 / 4 := by rw [hρ]; linarith
  have M := E.miss (y := y) (K := fun _ => K) (Θ := Θ) (ρ := ρ) (a := a) (κ := κ) (fun {j x K'} h hj => by
    obtain ⟨h1, h2, h3⟩ := act h hj
    refine ⟨h1, h2, h3, fun l => ?_⟩
    have h4 := (E.desc_rad hκ.le hκ1 (fun _ => haK) (fun h hj => ⟨(act h hj).1, (act h hj).2.2⟩) h hj.le l).2
    have h5 := abs_add_le ((P.XX x l - K' l) - (P.XX y l - K)) (P.XX y l - K)
    rw [sub_add_cancel] at h5
    have h6 : (j:ℝ) * (3 * Θ + 2 * (C * P.chi)) ≤ a * (3 * Θ + 2 * (C * P.chi)) := by
      have : (j:ℝ) ≤ a := by exact_mod_cast hj.le
      gcongr
    rw [hρ]; linarith [hXK l]) hρ1 hΘ0 hρ0 l a .zero (by omega)
  have c1 : P.cost κ a y ≤ Ē := by
    have h1 := E.cost_mono' (κ := κ) hak y
    have h2 := mul_nonneg hV.le (E.bad_nonneg κ k y)
    linarith
  have c2 : C * P.w * (2 * r / P.h) * P.cost κ a y ≤ G := by
    calc _ ≤ C * P.w * (2 * r / P.h) * Ē := by gcongr
      _ = G := by rw [hĒ, hG]; field_simp
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - prop y.m (y.S l) K := ⟨_, rfl⟩
  rw [← hp] at M
  have M1 : p ≤ G / a + C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi) + a * (4 * r * P.h) := by
    refine le_of_mul_le_mul_left ?_ ha0
    have e : (a:ℝ) * (G / a + C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi) + a * (4 * r * P.h)) =
        G + a * (C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi)) + a ^ 2 * (4 * r * P.h) := by field_simp
    rw [e]; linarith
  have M2 : C * (P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi) + a * (4 * r * P.h) ≤ C * θ + S₂ * δ := by
    have h1 : P.w * (r * (C * P.chi)) ≤ r * C * δ := by
      calc _ = r * C * (P.w * P.chi) := by ring
        _ ≤ _ := by gcongr; exact hχw.trans h1δ
    have h2 : C * P.chi ≤ C * δ := by gcongr; exact hχ.trans h1δ
    have h3 : (a:ℝ) * (3 * Θ + 2 * (C * P.chi)) ≤ a * (3 * (Θ₀ * δ) + 2 * (C * δ)) := by gcongr
    have h4 : P.w * (r * (C * P.chi)) + (ρ + Θ + C * P.chi) + P.chi ≤
        r * C * δ + (θ + a * (3 * (Θ₀ * δ) + 2 * (C * δ)) + Θ₀ * δ + C * δ) + δ := by rw [hρ]; linarith [hχ.trans h1δ]
    have h5 := mul_le_mul_of_nonneg_left h4 hC0.le
    have h6 : a * (4 * r * P.h) ≤ a * (4 * r * δ) := by gcongr; exact N.hle
    rw [hS₂]; linarith
  have M3 : S₂ * δ ≤ ζ / 8 := by
    have h1 : 8 * S₂ / ζ * δ = 8 * S₂ * δ / ζ := by ring
    rw [h1, div_le_one hζ] at hd4; linarith
  have M4 : G / a ≤ ζ / 8 := by
    rw [div_le_iff₀ hζ] at ha3
    rw [div_le_iff₀ ha0]; linarith
  have hCθ : θ ≤ C * θ := le_mul_of_one_le_left hθ0.le hC
  refine (E.to_row hy Hy.D1 l ((hXK l).trans (by linarith)) (by linarith) hθ0.le (Hy.hdd l)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← hp]; linarith

end Corner
