module

public import Mathlib.Tactic

@[expose] public section

open Finset
namespace Window.Pairs
noncomputable section

private theorem artificial_strip_two {b₁ b₂ δ ε P q R₁ R₂ : ℝ}
    (hq : 2 ≤ q) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsize : b₁ + b₂ ≤ 5 * b₁) (hP : 0 ≤ P)
    (hε : 0 ≤ ε) (hδε : ε ≤ δ / (100 * q))
    (hR₁ : b₁ * δ * P ≤ R₁) (hR₂ : -b₂ * ε * P ≤ R₂) :
    (b₁ + b₂) * δ * P / (4 * q) ≤ R₁ + R₂ := by
  have hq' : 0 < q := by linarith
  have hd : 0 ≤ δ := by
    exact (mul_nonneg hε (show 0 ≤ 100 * q by positivity)).trans
      ((le_div_iff₀ (by positivity : 0 < 100 * q)).mp hδε)
  have hlow : (b₁ + b₂) * δ * P / 5 ≤ b₁ * δ * P := by
    have := mul_le_mul_of_nonneg_right hsize (mul_nonneg hd hP)
    linarith
  have he : ε ≤ δ / (100 * q) := hδε
  have hb : -b₂ * ε * P ≥ -(b₁ + b₂) * (δ / (100 * q)) * P := by
    have hc : b₂ * ε * P ≤ (b₁ + b₂) * (δ / (100 * q)) * P := by gcongr; linarith
    linarith
  have hcoef : 1 / (4 * q) + 1 / (100 * q) ≤ (1 : ℝ) / 5 := by
    have h : 0 < 100 * q := by positivity
    apply (le_of_mul_le_mul_right · h)
    field_simp
    linarith
  have hh := mul_le_mul_of_nonneg_left hcoef
    (mul_nonneg (mul_nonneg (add_nonneg hb₁ hb₂) hd) hP)
  linarith only [show (b₁ + b₂) * δ * P / (4*q) + (b₁ + b₂) * (δ / (100*q)) * P
      ≤ (b₁ + b₂) * δ * P / 5 by
    convert hh using 1 <;> ring, hR₁, hR₂, hb, hlow]

private theorem artificial_bottom_two {b₁ b₂ q L z₁ z₂ : ℝ}
    (hq : 2 ≤ q) (hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂) (hL : 0 ≤ L)
    (hs : b₁ + b₂ ≤ 5 * b₁)
    (h₁ : z₁ ≤ -b₁ * (10 * q * L)) (h₂ : z₂ ≤ b₂ * L) :
    z₁ + z₂ ≤ -(b₁ + b₂) * L := by
  have hq' : 10 ≤ 10 * q := by linarith
  have ha := mul_le_mul_of_nonneg_left hq' (mul_nonneg hb₁ hL)
  have hb := mul_le_mul_of_nonneg_right hs hL
  nlinarith only [ha, hb, h₁, h₂, mul_nonneg hb₁ hL]

/-- §31.2 above the first completed groups. The two ordinary
partition certificates compose to a certificate for the parent. -/
theorem artificial_success_two_children
    (b₁ b₂ q δ ε P L z₁ z₂ R₁ R₂ : ℝ) (cert₁ cert₂ parentCert : Prop)
    (hq : 2 ≤ q) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsize₁ : b₁ + b₂ ≤ 5 * b₁) (hsize₂ : b₁ + b₂ ≤ 5 * b₂)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hδε : ε ≤ δ / (100 * q))
    (hz₁ : z₁ ≤ b₁ * L) (hz₂ : z₂ ≤ b₂ * L)
    (hpass₁ : z₁ ≤ -b₁ * (10 * q * L) ∨ b₁ * δ * P ≤ R₁ ∨ cert₁)
    (hpass₂ : z₂ ≤ -b₂ * (10 * q * L) ∨ b₂ * δ * P ≤ R₂ ∨ cert₂)
    (hc₁ : cert₁ → -b₁ * ε * P ≤ R₁) (hc₂ : cert₂ → -b₂ * ε * P ≤ R₂)
    (hjoin : cert₁ → cert₂ → parentCert) (hfail : ¬ parentCert)
    (hupper : R₁ + R₂ < (b₁ + b₂) * δ * P) :
    ((b₁ + b₂) * δ * P / (4 * q) ≤ R₁ + R₂ ∧ R₁ + R₂ < (b₁ + b₂) * δ * P) ∨
      ((z₁ ≤ -b₁ * (10 * q * L) ∨ z₂ ≤ -b₂ * (10 * q * L)) ∧
        z₁ + z₂ ≤ -(b₁ + b₂) * L) := by
  have hq' : 0 < q := by linarith
  have hd : 0 ≤ δ := by
    exact (mul_nonneg hε (show 0 ≤ 100 * q by positivity)).trans
      ((le_div_iff₀ (by positivity : 0 < 100 * q)).mp hδε)
  have hneg₁ : b₁ * δ * P ≤ R₁ → -b₁ * ε * P ≤ R₁ :=
    fun h => (show -b₁ * ε * P ≤ b₁ * δ * P by
      have hl : -b₁ * ε * P ≤ 0 := by nlinarith only [mul_nonneg (by positivity : 0 ≤ b₁ * ε) hP]
      exact hl.trans (by positivity)).trans h
  have hneg₂ : b₂ * δ * P ≤ R₂ → -b₂ * ε * P ≤ R₂ :=
    fun h => (show -b₂ * ε * P ≤ b₂ * δ * P by
      have hl : -b₂ * ε * P ≤ 0 := by nlinarith only [mul_nonneg (by positivity : 0 ≤ b₂ * ε) hP]
      exact hl.trans (by positivity)).trans h
  rcases hpass₁ with hn₁ | ha₁ | hp₁
  · exact Or.inr ⟨Or.inl hn₁, artificial_bottom_two hq hb₁ hb₂ hL hsize₁ hn₁ hz₂⟩
  · rcases hpass₂ with hn₂ | ha₂ | hp₂
    · exact Or.inr ⟨Or.inr hn₂, by
        simpa only [add_comm] using artificial_bottom_two hq hb₂ hb₁ hL (by simpa [add_comm] using hsize₂) hn₂ hz₁⟩
    · exact Or.inl ⟨artificial_strip_two hq hb₁ hb₂ hsize₁ hP hε hδε ha₁ (hneg₂ ha₂), hupper⟩
    · exact Or.inl ⟨artificial_strip_two hq hb₁ hb₂ hsize₁ hP hε hδε ha₁ (hc₂ hp₂), hupper⟩
  · rcases hpass₂ with hn₂ | ha₂ | hp₂
    · exact Or.inr ⟨Or.inr hn₂, by
        simpa only [add_comm] using artificial_bottom_two hq hb₂ hb₁ hL (by simpa [add_comm] using hsize₂) hn₂ hz₁⟩
    · exact Or.inl ⟨by
        simpa only [add_comm] using artificial_strip_two hq hb₂ hb₁ (by simpa [add_comm] using hsize₂) hP hε hδε ha₂ (hc₁ hp₁),
        hupper⟩
    · exact False.elim (hfail (hjoin hp₁ hp₂))

/-- §31.2 at a first completed group. If every row has an ordinary
certificate, the group has an ordinary partition. A failed group
therefore has either a bottom row or an artificial row. -/
theorem artificial_success_first_group {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (q δ ε P L : ℝ) (z R : ι → ℝ) (cert : ι → Prop)
    (hq : 2 ≤ q) (hS : (S.card : ℝ) ≤ q + 2)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hδε : ε ≤ δ / (100 * q))
    (hz : ∀ i ∈ S, z i ≤ L)
    (hpass : ∀ i ∈ S, z i ≤ -(10 * q * L) ∨ δ * P ≤ R i ∨ cert i)
    (hc : ∀ i ∈ S, cert i → -ε * P ≤ R i)
    (hfail : ¬ ∀ i ∈ S, cert i) (hupper : (∑ i ∈ S, R i) < S.card * δ * P) :
    ((S.card : ℝ) * δ * P / (4 * q) ≤ ∑ i ∈ S, R i) ∧
      ((∑ i ∈ S, R i) < S.card * δ * P) ∨
    (∃ i ∈ S, z i ≤ -(10 * q * L)) ∧ ((∑ i ∈ S, z i) ≤ -(S.card : ℝ) * L) := by
  classical
  have hq' : 0 < q := by linarith
  have hd : 0 ≤ δ := by
    exact (mul_nonneg hε (show 0 ≤ 100 * q by positivity)).trans
      ((le_div_iff₀ (by positivity : 0 < 100 * q)).mp hδε)
  have hε' : 100 * q * ε ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 100*q)).mp hδε]
  by_cases hbottom : ∃ i ∈ S, z i ≤ -(10 * q * L)
  · right
    refine ⟨hbottom, ?_⟩
    obtain ⟨j, hj, hbot⟩ := hbottom
    have hrest : ∑ i ∈ S.erase j, z i ≤ ((S.card : ℝ) - 1) * L := by
      have h := sum_le_sum (s := S.erase j) (fun i hi => hz i (mem_of_mem_erase hi))
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hj,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨j, hj⟩)), Nat.cast_one] at h
      exact h
    rw [← sum_erase_add _ _ hj]
    nlinarith [mul_nonneg hL (show 0 ≤ q + 2 - (S.card : ℝ) by linarith),
      mul_nonneg hL (show 0 ≤ q - 2 by linarith)]
  · left
    refine ⟨?_, hupper⟩
    push Not at hfail hbottom
    obtain ⟨j, hj, hjcert⟩ := hfail
    have hjR : δ * P ≤ R j := ((hpass j hj).resolve_left (not_le.mpr (hbottom j hj))).resolve_right hjcert
    have hrow (i : ι) (hi : i ∈ S) : -ε * P ≤ R i := by
      rcases (hpass i hi).resolve_left (not_le.mpr (hbottom i hi)) with h | h
      · have hl : -ε * P ≤ 0 := by nlinarith only [mul_nonneg hε hP]
        exact hl.trans ((mul_nonneg hd hP).trans h)
      · exact hc i hi h
    have hrest : -(q + 1) * ε * P ≤ ∑ i ∈ S.erase j, R i := by
      have h := sum_le_sum (s := S.erase j) (fun i hi => hrow i (mem_of_mem_erase hi))
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hj,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨j, hj⟩)), Nat.cast_one] at h
      nlinarith [mul_nonneg (mul_nonneg hε hP) (show 0 ≤ q + 2 - (S.card : ℝ) by linarith)]
    have hhalf : (q + 1) * ε * P ≤ δ * P / 2 := by
      nlinarith [mul_nonneg hP (show 0 ≤ δ - 100*q*ε by linarith),
        mul_nonneg (mul_nonneg hε hP) (show 0 ≤ q - 2 by linarith)]
    have hcoef : (S.card : ℝ) / (4 * q) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * q)).2
      linarith
    have hstrip := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hd hP)
    rw [← sum_erase_add _ _ hj]
    have hh : (S.card : ℝ) * δ * P / (4 * q) ≤ δ * P / 2 := by
      convert hstrip using 1 <;> ring
    linarith only [hh, hhalf, hrest, hjR]

end
end Window.Pairs
