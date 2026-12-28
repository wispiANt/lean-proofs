module

public import FixedProof.LongClipPowers
public import FixedProof.ChainVariationTail
public import FixedProof.Scores.Tail

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 850000 in
/-- The maximum of the increment tails on the long clip has a
superpolynomial bound after fixing the clipping parameter. -/
theorem long_clip_increment_tails {r n m t u d K : ℕ} {h η δ C : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (hδ : 0 < δ) (hC : 0 ≤ C) {c : Fin n → ℝ}
    (cent : Centred m c) (coord : ∀ x, |c x| ≤ C) (norm : normSq c ≤ C ^ 2 * (m : ℝ))
    (q : ℕ) :
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let B := (r - 1) * L
    let P := √(m : ℝ)
    Frame r n t u d m K L →
    (B : ℝ) ≤ (m : ℝ) / (64 * r) →
    (∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), avg n m
      (fun σ => ii (δ * P / 4 < |lin c (chain m d σ (rank K j)) - lin c (chain m d σ K)|))) ≤
      (4 * Real.exp (3 * (r : ℝ) * C ^ 2 * Real.exp C) *
        ((5 * (q + 2) : ℕ).factorial : ℝ) / (δ / 4) ^ (5 * (q + 2))) / P ^ q := by
  intro L B P frame fit
  let A := (m : ℝ) ^ (1 / 10 : ℝ)
  let ρ := 1 / A ^ 4
  let Q := 3 * (r : ℝ) * C ^ 2 * A ^ 6
  let E := 3 * (r : ℝ) * C ^ 2 * Real.exp C
  obtain ⟨A1, powP, powm, powL, _⟩ := long_clip_powers cut.m0
  change P = A ^ 5 at powP
  change (L : ℝ) ≤ A ^ 6 at powL
  have A0 : 0 < A := by change 1 ≤ A at A1; linarith
  have ρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have ρ1 : ρ ≤ 1 := by
    apply div_le_one_of_le₀
    · exact one_le_pow₀ A1
    · positivity
  have Q0 : 0 ≤ Q := by dsimp [Q]; positivity
  have P0 : 0 < P := cut.P0
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast cut.N0
  have Nhalf : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have a := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [a, cut.hN]
  have BL : L ≤ B := by
    have := cut.hr
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have Bm : (B : ℝ) ≤ m := fit.trans (div_le_self cut.m0'.le (by linarith only [cut.r3]))
  have Kfit : B ≤ K := by
    have f : (r + 2) * (B + r) ≤ K := frame.hK
    have a := Nat.mul_le_mul_right (B + r) (show 1 ≤ r + 2 by omega)
    omega
  have ranks (j : ℤ) (hj : j ∈ Ioc (-(B : ℤ)) (L : ℤ)) :
      (rank K j : ℤ) = (K : ℤ) + j := by
    have lo := (mem_Ioc.mp hj).1
    unfold rank
    omega
  have maxFit : K + B ≤ m ∧ K + B ≤ d := by
    have a : 2 * K ≤ r * K := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_right K (show 2 ≤ r by have := cut.hr; omega)
    have b := frame.hm
    have c : (r + 2) * (B + r) + (u + t - 1) + K ≤ d := frame.he
    have e := Nat.mul_le_mul_right (B + r) (show 1 ≤ r + 2 by omega)
    omega
  have proxy {k k' : ℕ} (gap : k' - k ≤ B) :
      (((k' - k : ℕ) : ℝ) / (m : ℝ) * ∑ x ∈ inside n m, c x ^ 2) +
      (((k' - k : ℕ) : ℝ) / (n - m : ℕ) * ∑ x ∈ (inside n m)ᶜ, c x ^ 2) ≤ Q := by
    let G : ℝ := ((k' - k : ℕ) : ℝ)
    have G0 : 0 ≤ G := by dsimp [G]; positivity
    have G1 : G ≤ (r : ℝ) * A ^ 6 := by
      have a : G ≤ (B : ℝ) := by dsimp [G]; exact_mod_cast gap
      have b : (B : ℝ) ≤ (r : ℝ) * A ^ 6 := by
        dsimp [B]
        push_cast [Nat.cast_sub (show 1 ≤ r by have := cut.hr; omega)]
        nlinarith only [mul_le_mul_of_nonneg_left powL (show (0 : ℝ) ≤ r - 1 by linarith only [cut.r3]), pow_nonneg A0.le 6]
      exact a.trans b
    have sub {I : Finset (Fin n)} : (∑ x ∈ I, c x ^ 2) ≤ C ^ 2 * (m : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)).trans norm
    have h₁ : G / (m : ℝ) * ∑ x ∈ inside n m, c x ^ 2 ≤ G * C ^ 2 := by
      calc
        _ ≤ G / (m : ℝ) * (C ^ 2 * m) := mul_le_mul_of_nonneg_left sub (by positivity)
        _ = _ := by field_simp [cut.m0'.ne']
    have h₂ : G / (n - m : ℕ) * ∑ x ∈ (inside n m)ᶜ, c x ^ 2 ≤ 2 * G * C ^ 2 := by
      calc
        _ ≤ G / (n - m : ℕ) * (C ^ 2 * m) := mul_le_mul_of_nonneg_left sub (by positivity)
        _ = G * C ^ 2 * ((m : ℝ) / (n - m : ℕ)) := by ring
        _ ≤ _ := by
          have H := (div_le_iff₀ N0).mpr Nhalf
          nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg G0 (sq_nonneg C))]
    change G / (m : ℝ) * (∑ x ∈ inside n m, c x ^ 2) +
        G / (n - m : ℕ) * (∑ x ∈ (inside n m)ᶜ, c x ^ 2) ≤ 3 * (r : ℝ) * C ^ 2 * A ^ 6
    exact (add_le_add h₁ h₂).trans (by nlinarith only [mul_le_mul_of_nonneg_right G1 (sq_nonneg C)])
  have expo : -ρ * (δ * P / 4) + ρ ^ 2 * Q * Real.exp (ρ * C) ≤ E - (δ / 4) * A := by
    have ep : ρ * (δ * P / 4) = δ / 4 * A := by dsimp only [ρ]; rw [powP]; field_simp [A0.ne'] <;> ring
    have eq : ρ ^ 2 * Q = 3 * (r : ℝ) * C ^ 2 / A ^ 2 := by dsimp [ρ, Q]; field_simp [A0.ne']
    rw [neg_mul, ep, eq]
    have e1 : Real.exp (ρ * C) ≤ Real.exp C := Real.exp_le_exp.mpr (mul_le_of_le_one_left hC ρ1)
    have e2 : 3 * (r : ℝ) * C ^ 2 / A ^ 2 ≤ 3 * (r : ℝ) * C ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ A1)
    have ww := mul_le_mul e2 e1 (Real.exp_pos _).le (by positivity : 0 ≤ 3 * (r : ℝ) * C ^ 2)
    dsimp only [E]
    linarith only [ww]
  have per (j : ℤ) (hj : j ∈ Ioc (-(B : ℤ)) (L : ℤ)) :
      avg n m (fun σ => ii (δ * P / 4 < |lin c (chain m d σ (rank K j)) - lin c (chain m d σ K)|)) ≤
        2 * Real.exp (E - δ / 4 * A) := by
    have rk := ranks j hj
    have ⟨lo, hi⟩ := mem_Ioc.mp hj
    have mx : rank K j ≤ K + B := by omega
    have prm {k k' : ℕ} (kk : k ≤ k') (hi : k' ≤ K + B) (x : k' - k ≤ B) :=
      chain_increment_tail cut.mn kk (hi.trans maxFit.1) (hi.trans maxFit.2)
        (by have := cut.hdm; omega) cent ρ0 Q0 coord (proxy x) (Y := δ * P / 4)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) (by norm_num))
    by_cases ordered : K ≤ rank K j
    · simpa only [ii] using prm ordered mx (by omega)
    · simpa only [ii, abs_sub_comm] using prm (show rank K j ≤ K by omega) (Nat.le_add_right K B) (by omega)
  let G := Real.exp E * ((5 * (q + 2) : ℕ).factorial : ℝ) / (δ / 4) ^ (5 * (q + 2))
  have tail := long_clip_exp_tail A1 powP (show 0 < δ / 4 by positivity) (q + 2) (C := E)
  have cards : ((Ioc (-(B : ℤ)) (L : ℤ)).card : ℝ) ≤ 2 * P ^ 2 := by
    rw [Int.card_Ioc, Real.sq_sqrt cut.m0'.le]
    have e : ((L : ℤ) - -(B : ℤ)).toNat = B + L := by omega
    rw [e, Nat.cast_add]
    have bl : (L : ℝ) ≤ B := by exact_mod_cast BL
    linarith only [Bm, bl]
  calc
    _ ≤ ((Ioc (-(B : ℤ)) (L : ℤ)).card : ℝ) * (2 * Real.exp (E - δ / 4 * A)) :=
      by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ per
    _ ≤ (2 * P ^ 2) * (2 * (G / P ^ (q + 2))) :=
      mul_le_mul cards (mul_le_mul_of_nonneg_left tail (by norm_num)) (by positivity) (by positivity)
    _ = _ := by dsimp [G, E]; rw [pow_add]; field_simp [P0.ne'] <;> ring

end Last
