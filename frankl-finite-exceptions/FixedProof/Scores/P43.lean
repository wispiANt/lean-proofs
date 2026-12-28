module

public import FixedProof.Scores.ProdB
public import FixedProof.Scores.SmoothB
public import FixedProof.Scores.SplitD

@[expose] public section

/-! # Lemma 43(a) on two label sets -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {d : Fin n → ℝ} {Q β : ℝ}

open Last.Sc LastTools

/-- `𝒫g(x) = E g(-θ x + √(ω Q) ζ)`, `ζ` standard normal; `θ = 1/b`, `ω Q = (b-1) Q/(b r)` -/
noncomputable def PG (θ ω Q : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, g (-(θ * x) + √(ω * Q) * z) ∂gau

/-- the mean over a uniform row of offset `j` -/
theorem row_smean (j : ℤ) (Φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    E2 U V (atR κ e j Φ) = smean U (pI U κ j).card fun X => smean V (pO V e j).card fun Y => Φ X Y := by
  unfold E2 atR smean
  rw [← expect_im (U := U) (pI U κ j) fun X => 𝔼 Y ∈ powersetCard (pO V e j).card V, Φ X Y]
  exact expect_congr rfl fun w _ => expect_im (U := V) (pO V e j) fun Y => Φ (w.im (pI U κ j)) Y

/-- **Lemma 43(a)** on two label sets: `E (T - F(X_T)) g(Z_T) = M(g + (r-1) 𝒫g) + error`. -/
theorem lemma43a (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hU : 0 < U.card) (hd : Score U V d Q) {g g1 g2 : ℝ → ℝ} {A₀ A₁ A₂ : ℝ} (hg : Smo g g1 A₀ A₁ A₂)
    (hβ : 0 < β) (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j)))
    {θ ω ϱ R' a Q' B₁ B₂ B₃ ε : ℝ} (hω : 0 ≤ ω) (hR : 0 ≤ R')
    (sh : ∀ j ∈ Ioc (-B) L, Sc.Share U.card (pI U κ j).card (pI U κ 0).card θ ω ϱ R' ∧ Sc.Share V.card (pO V e j).card (pO V e 0).card θ ω ϱ R')
    (ha : 0 ≤ a) (ha1 : ∀ x ∈ U, |d x| ≤ a) (ha2 : ∀ x ∈ V, |d x| ≤ a) (hQ' : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q') (tm : Tame g g1 g2 B₁ B₂ B₃) (hε : 0 ≤ ε)
    (he : 8 * ((a * (64 * B₂ * √Q' + 8 * B₃ * Q')) ^ 2 + B₁ ^ 2 * ϱ ^ 2 * Q' + B₂ ^ 2 * (1 + 3 * R') * a ^ 2 * Q' + B₂ ^ 2 * ϱ ^ 2 * Q' ^ 2) ≤ ε ^ 2) :
    |E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) * gd d g (XT f κ e B L w w') (YT f κ e B L w w')) -
      MM U V f κ e B L (gd d fun x => g x + (r - 1) * PG θ ω Q' g x)| ≤
      128 * r * D ^ 2 * (β * (5 * A₁ * √Q + 10 * A₂ * Q)) + 2048 * r * A₀ * D ^ 2 / (p₁ ^ 4 * U.card) + 3072 * r * D ^ 2 * (2 * A₁ * √(β * Q)) / (p₁ ^ 2 * √U.card) +
        32 * r * D * ε := by
  have hr := hn.toNum.room
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have p := prod43 h hn hUV hD1 hD hU (soft_smooth hn.toNum hd hg hβ hβ1 hβ2)
  have s0 := sum_layers h hr hD1 hD (k := 0) (by norm_num)
  simp only [pow_zero, one_mul] at s0
  set G := gd d g with hG
  set P := gd d (PG θ ω Q' g) with hP
  have one : ∀ j ∈ Ioc (-B) L, |E2 U V (fun w w' => atR κ e j (lay f j) w w' * atR κ e j (dis2 U V (pI U κ 0).card (pO V e 0).card G) w w') -
      E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e j P w w'| ≤ √(err U V f κ e j) * ε := by
    intro j hj
    obtain ⟨s, s'⟩ := sh j hj
    have l := lemma42 s s' hω hR hd.cU hd.cV ha ha1 ha2 hQ' fun _ => tm
    have m := row_smean (U := U) (V := V) (κ := κ) (e := e) j fun X Y => (dis2 U V (pI U κ 0).card (pO V e 0).card G X Y - P X Y) ^ 2
    have m' : E2 U V (fun w w' => atR κ e j (fun X Y => dis2 U V (pI U κ 0).card (pO V e 0).card G X Y - P X Y) w w' ^ 2) ≤ ε ^ 2 := by
      refine le_trans (le_of_eq ?_) (l.trans he)
      exact m
    have c := E2_cs (U := U) (V := V) (atR κ e j (lay f j)) (atR κ e j fun X Y => dis2 U V (pI U κ 0).card (pO V e 0).card G X Y - P X Y)
    rw [← E2_sub]
    have e1 : (fun w w' => atR (U := U) (V := V) κ e j (lay f j) w w' * atR κ e j (dis2 U V (pI U κ 0).card (pO V e 0).card G) w w' - atR κ e j (lay f j) w w' * atR κ e j P w w') =
        fun w w' => atR κ e j (lay f j) w w' * atR κ e j (fun X Y => dis2 U V (pI U κ 0).card (pO V e 0).card G X Y - P X Y) w w' := by
      funext w w'; unfold atR; ring
    rw [e1]
    refine c.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hε, m'⟩) (Real.sqrt_nonneg _)
  have two : |MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G) - MM U V f κ e B L P| ≤ 32 * D * ε := by
    unfold MM
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right s0 hε
  have lin2 : MM U V f κ e B L (gd d fun x => g x + (r - 1) * PG θ ω Q' g x) = MM U V f κ e B L G + (r - 1) * MM U V f κ e B L P := by
    unfold MM
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← E2_mul, ← E2_add]; congr 1; funext w w'; simp only [hG, hP, atR, gd]; ring
  rw [lin2]
  have D0 : 0 < D := by linarith
  have q : |((r : ℝ) - 1) * (MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G) - MM U V f κ e B L P)| ≤ 32 * r * D * ε := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
    refine (mul_le_mul_of_nonneg_left two (by linarith)).trans ?_
    have : 0 ≤ D * ε := by positivity
    nlinarith
  have key := abs_add_le (E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) * G (XT f κ e B L w w') (YT f κ e B L w w')) -
      (MM U V f κ e B L G + (r - 1) * MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G)))
    (((r : ℝ) - 1) * (MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G) - MM U V f κ e B L P))
  refine le_trans (le_of_eq ?_) (key.trans (add_le_add p q))
  congr 1; ring

end Last
