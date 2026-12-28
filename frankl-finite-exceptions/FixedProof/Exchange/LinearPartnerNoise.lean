module

public import FixedProof.Exchange.ScoreMoments
public import FixedProof.Exchange.NoiseWindow

@[expose] public section

/-! Continuity in the prefix sizes for the linear part of a partner perturbation. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

noncomputable def weightedPrefix {m N : ℕ} (k : ℝ) (a : ℤ) (c : Fin m → ℝ)
    (w : Orders m N) : ℝ := (k / (m - (a : ℝ))) * subScore c (orderPrefix w.1 a)

theorem weightedPrefix_sq {m N : ℕ} (hm : 1 < m) (k : ℝ) (a : ℤ)
    (h₀ : 0 ≤ a) (h₁ : a < m) (c : Fin m → ℝ) (hc : ∑ x, c x = 0) :
    EE (fun w : Orders m N => weightedPrefix k a c w ^ 2) =
      k ^ 2 * (a : ℝ) / (m * (m - 1) * (m - (a : ℝ))) * ∑ x, c x ^ 2 := by
  have ea : ((orderPrefix (1 : Equiv.Perm (Fin m)) a).card : ℝ) = a := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin m)) h₀ h₁.le
  have den : 0 < (m : ℝ) - a := sub_pos.2 (by exact_mod_cast h₁)
  have m1 : (1 : ℝ) < m := by exact_mod_cast hm
  have e := perm_score (orderPrefix (1 : Equiv.Perm (Fin m)) a) c hc hm
  rw [ea] at e
  unfold weightedPrefix EE
  simp only [mul_pow, ← mul_expect]
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]
  rw [show (𝔼 w : Equiv.Perm (Fin m), subScore c (orderPrefix w a) ^ 2) =
      𝔼 w : Equiv.Perm (Fin m), subScore c ((orderPrefix 1 a).image w) ^ 2 from
    expect_congr rfl fun w _ => by rw [orderPrefix_image w a]]
  change (k / ((m : ℝ) - a))^2 *
      EE (fun w : Equiv.Perm (Fin m) => subScore c ((orderPrefix 1 a).image w)^2) = _
  rw [e]
  field_simp

theorem linear_partner_first {m N B L : ℕ} {K E a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haA : a ≤ K + L) (hbC : b ≤ E + B)
    (hA : 2 * (K + (L : ℤ)) < m) (hC : 2 * (E + (B : ℤ)) < N)
    (hK : 0 ≤ K) (c : Fin m → ℝ) (hc : ∑ x, c x = 0) :
    valueAt (partnerAverage B L K E (fun w => -subScore c (inside K 0 w))) a b =
      (weightedPrefix (N := N) K a c) := by
  funext w
  have room := rectangle_room (B := B) (L := L) (K := K) (E := E) w ha hb haA hbC hA hC
  have e := partner_central_score room.1.le room.2.le c (fun _ => 0) hc (by simp)
  dsimp only at e
  simp only [subScore, sum_const_zero, mul_zero, sub_zero, score, add_zero] at e
  have eqK : ((orderPrefix (1 : Equiv.Perm (Fin m)) K).card : ℝ) = K := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin m)) hK (by omega : K ≤ m)
  have eXa : ((orderPrefix w.1 a).card : ℝ) = a := by
    exact_mod_cast card_orderPrefix w.1 ha (by omega : a ≤ m)
  have eX : ((orderPrefix w.1 a)ᶜ.card : ℝ) = m - (a : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show (orderPrefix w.1 a).card ≤ m by
      simpa using card_le_univ (orderPrefix w.1 a)), eXa]
  unfold valueAt partnerAverage
  rw [expect_neg_distrib]
  have e' : partnerAverage B L K E (fun w => subScore c (inside K 0 w))
      (orderPrefix w.1 a) (orderPrefix w.2 b) =
        -(K / (m - (a : ℝ))) * ∑ x ∈ orderPrefix w.1 a, c x :=
    e.trans (by rw [eqK, eX])
  change -partnerAverage B L K E _ _ _ = _
  rw [e']
  simp only [weightedPrefix, subScore, neg_mul, neg_neg]

theorem weighted_variance_difference {m N : ℕ} (hm : 1 < m) {a A : ℤ}
    (ha : 0 ≤ a) (hA : a ≤ A) (htop : 2 * A < m)
    {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ m) (c : Fin m → ℝ) (hc : ∑ x, c x = 0) :
    EE (fun w : Orders m N => weightedPrefix k A c w ^ 2) -
      EE (fun w : Orders m N => weightedPrefix k a c w ^ 2) ≤
      8 * ((A : ℝ) - a) / m * ∑ x, c x ^ 2 := by
  let q := ∑ x, c x ^ 2
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have m1 : (1 : ℝ) < m := by exact_mod_cast hm
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have rt : (2 : ℝ) * A < m := by exact_mod_cast htop
  have ra : (a : ℝ) ≤ A := by exact_mod_cast hA
  have rA : (0 : ℝ) ≤ A := by exact_mod_cast ha.trans hA
  have ek : k ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hk₀ hk₁ 2
  have den : (m : ℝ)^3 / 8 ≤ (m - 1) * (m - (A : ℝ)) * (m - (a : ℝ)) := by
    have e₁ : (m : ℝ) / 2 ≤ m - 1 := by linarith
    have e₂ : (m : ℝ) / 2 ≤ m - (A : ℝ) := by linarith
    have e₃ : (m : ℝ) / 2 ≤ m - (a : ℝ) := by linarith
    have z := mul_le_mul e₁ e₂ (by positivity : 0 ≤ (m : ℝ) / 2) (by linarith : 0 ≤ (m : ℝ) - 1)
    have z' := mul_le_mul z e₃ (by positivity : 0 ≤ (m : ℝ) / 2) (mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 1) (by linarith : 0 ≤ (m : ℝ) - (A : ℝ)))
    exact (show (m : ℝ)^3 / 8 = (m / 2) * (m / 2) * (m / 2) by ring).le.trans z'
  have dA : (0 : ℝ) < m - (A : ℝ) := by linarith
  have da : (0 : ℝ) < m - (a : ℝ) := by linarith
  rw [weightedPrefix_sq hm k A (ha.trans hA) (by omega) c hc,
    weightedPrefix_sq hm k a ha (by omega) c hc]
  change _ ≤ 8 * ((A : ℝ) - a) / m * q
  calc
    _ = (k^2 / ((m - 1) * (m - (A : ℝ)) * (m - (a : ℝ)))) * (((A : ℝ) - a) * q) := by field_simp; ring
    _ ≤ ((m : ℝ)^2 / (m^3 / 8)) * (((A : ℝ) - a) * q) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sub_nonneg.2 ra) q0)
      exact div_le_div_of_nonneg_left (sq_nonneg k) (by positivity) den |>.trans
        (div_le_div_of_nonneg_right ek (by positivity))
    _ = _ := by field_simp <;> ring

end Exchange
