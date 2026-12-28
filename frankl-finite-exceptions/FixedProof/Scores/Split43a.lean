module

public import FixedProof.Scores.SplitD
public import FixedProof.Scores.SplitE
public import FixedProof.Scores.RangeA
public import FixedProof.Scores.SmoothB
public import FixedProof.Scores.ProdB
public import FixedProof.Scores.L39D

@[expose] public section

/-! **Lemma 43(a)**: Lemma 42 for the mean over a disjoint row of offset `0`, put into `prod43`. -/
open Finset MeasureTheory LastTools
open scoped BigOperators Classical

namespace Last.Sc
variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}
variable {d : α → ℝ} {g g1 g2 : ℝ → ℝ} {A₀ B₁ B₂ B₃ ε a Q Q' : ℝ}

/-- all rows of the clip have the share `1/r` of both sides up to `ε` -/
structure Near (U V : Finset α) (r : ℕ) (B κ e : ℤ) (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  e1 : ε ≤ 1 / 100
  u1 : 1 ≤ ε * U.card
  v1 : 1 ≤ ε * V.card
  ku : |(κ : ℝ) - U.card / r| + B ≤ ε * U.card
  ev : |(e : ℝ) - V.card / r| + B ≤ ε * V.card

theorem Num.cards (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) : ((pI U κ j).card : ℤ) = κ + j ∧ ((pO V e j).card : ℤ) = e - j := by
  have hB := hn.LB.1
  have r3 : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have R0 : 0 ≤ R := by linarith [hn.hR]
  have k1 : R + B ≤ κ := by
    have h1 := hn.k1
    have h2 : 0 ≤ p₁ * U.card := mul_nonneg hn.hp.le (Nat.cast_nonneg _)
    exact_mod_cast (by linarith : (R : ℝ) + B ≤ κ)
  have k2 := hn.k2
  have e1 := hn.e1
  have e2 := hn.e2
  obtain ⟨j1, j2⟩ := abs_le.mp hj
  have k3 : 3 * κ ≤ r * κ := by gcongr; linarith
  have e3 : 2 * e ≤ (r - 1) * e := by gcongr <;> linarith
  constructor
  · unfold pI; rw [card_iv le_rfl (by linarith) (by linarith)]; ring
  · unfold pO; rw [card_iv le_rfl (by linarith) (by linarith)]; ring

/-- the mean square error of Lemma 42 for scores bounded by `a`, square sum `Q` and shares up to `ε` -/
noncomputable def E42 (a B₁ B₂ B₃ ε Q : ℝ) : ℝ :=
  8 * ((a * (64 * B₂ * √Q + 8 * B₃ * Q)) ^ 2 + B₁ ^ 2 * (6 * ε) ^ 2 * Q + B₂ ^ 2 * (1 + 3 * 3) * a ^ 2 * Q + B₂ ^ 2 * (6 * ε) ^ 2 * Q ^ 2)

/-- the variance of `𝒫`: `(r - 2)/(r (r - 1)) Q` -/
noncomputable def sg (r : ℕ) (Q : ℝ) : ℝ := √(((r : ℝ) - 2) / (r * (r - 1)) * Q)

/-- **Lemma 42 for one function**, along the chain -/
theorem dis2_pop (hn : Num r U.card V.card B L κ e p₁ R) (nr : Near U V r B κ e ε) (t : Tame g g1 g2 B₁ B₂ B₃) (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    (ha : 0 ≤ a) (hU : ∀ x ∈ U, |d x| ≤ a) (hV : ∀ x ∈ V, |d x| ≤ a) (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q') {j : ℤ} (hj : |j| ≤ B) :
    E2 U V (fun w w' => atR κ e j (fun X Y => dis2 U V (pI U κ 0).card (pO V e 0).card (gd d g) X Y - gd d (Pop (-(1 / ((r : ℝ) - 1))) (sg r Q') g) X Y) w w' ^ 2) ≤
      E42 a B₁ B₂ B₃ ε Q' := by
  have hB := hn.LB.1
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have Br : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have jr : |(j : ℝ)| ≤ B := by exact_mod_cast hj
  obtain ⟨j1, j2⟩ := abs_le.mp jr
  obtain ⟨c1, c2⟩ := Num.cards hn hj
  obtain ⟨c3, c4⟩ := Num.cards hn (j := 0) (by simpa using hB)
  have c1' : ((pI U κ j).card : ℝ) = κ + j := by exact_mod_cast c1
  have c2' : ((pO V e j).card : ℝ) = e - j := by exact_mod_cast c2
  rw [add_zero] at c3
  rw [sub_zero] at c4
  have c3' : ((pI U κ 0).card : ℝ) = κ := by exact_mod_cast c3
  have c4' : ((pO V e 0).card : ℝ) = e := by exact_mod_cast c4
  have ku := nr.ku
  have ev := nr.ev
  obtain ⟨k1, k2⟩ := abs_le.mp (le_refl |(κ : ℝ) - U.card / r|)
  obtain ⟨v1, v2⟩ := abs_le.mp (le_refl |(e : ℝ) - V.card / r|)
  have s := share_of (u := U.card) (k := (pI U κ j).card) (p := (pI U κ 0).card) hn.hr nr.e0 nr.e1 nr.u1
    (by rw [c1', abs_le]; constructor <;> linarith) (by rw [c3']; linarith)
  have s' := share_of (u := V.card) (k := (pO V e j).card) (p := (pO V e 0).card) hn.hr nr.e0 nr.e1 nr.v1
    (by rw [c2', abs_le]; constructor <;> linarith) (by rw [c4']; linarith)
  have hω : 0 ≤ ((r : ℝ) - 2) / (r * (r - 1)) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have key := lemma42 s s' hω (by norm_num) cU cV ha hU hV hQ (H := fun _ => g) (H1 := fun _ => g1) (H2 := fun _ => g2) fun _ => t
  unfold atR
  rw [E2_pc (pI U κ j) (pO V e j) fun X Y => (dis2 U V (pI U κ 0).card (pO V e 0).card (gd d g) X Y - gd d (Pop (-(1 / ((r : ℝ) - 1))) (sg r Q') g) X Y) ^ 2]
  refine le_trans (le_of_eq ?_) key
  unfold smean dis2 gd Pop sg
  simp only [neg_mul]

/-- **Lemma 43(a)** with explicit errors, for the cutoff `T` of a test on two label sets with `E T¹² ≤ D¹²`:
`E (T - F(X_T)) g(d(X_T)) = M(g + b 𝒫g) + error`, `b = r - 1`. `d` is the scaled score `c/P`. -/
theorem lemma43a (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hU0 : 0 < U.card) (nr : Near U V r B κ e ε)
    (t : Tame g g1 g2 B₁ B₂ B₃) (bd : ∀ x, |g x| ≤ A₀) (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    (ha : 0 ≤ a) (hU : ∀ x ∈ U, |d x| ≤ a) (hV : ∀ x ∈ V, |d x| ≤ a) (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q)
    {β : ℝ} (hβ : 0 < β) (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    |E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) *
        gd d g (XT f κ e B L w w') (YT f κ e B L w w')) -
      MM U V f κ e B L (gd d fun y => g y + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g y)| ≤
      128 * r * D ^ 2 * (β * (5 * B₁ * √Q + 10 * B₂ * Q)) + 2048 * r * A₀ * D ^ 2 / (p₁ ^ 4 * U.card) +
        3072 * r * D ^ 2 * (2 * B₁ * √(β * Q)) / (p₁ ^ 2 * √U.card) + (r - 1) * (32 * D * √(E42 a B₁ B₂ B₃ ε Q)) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have qU : 0 ≤ ∑ x ∈ U, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have qV : 0 ≤ ∑ x ∈ V, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs : Smo g g1 A₀ B₁ B₂ := ⟨bd, t.b1, fun x y => t.lip0 y x, fun x y => taylor_quad t.d1 t.d2 t.b2 x y⟩
  have main := prod43 h hn hUV hD1 hD hU0 (soft_smooth hn.toNum ⟨cU, cV, by linarith, by linarith⟩ hs hβ hβ1 hβ2 (Q := Q))
  set ψ := dis2 U V (pI U κ 0).card (pO V e 0).card (gd d g)
  set π := gd d (Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g)
  have diff : |MM U V f κ e B L ψ - MM U V f κ e B L π| ≤ 32 * D * √(E42 a B₁ B₂ B₃ ε Q) := by
    have s0 := sum_layers h hn.toNum.room hD1 hD (k := 0) (by norm_num)
    simp only [pow_zero, one_mul] at s0
    unfold MM
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right s0 (Real.sqrt_nonneg _))))
    have hj' : |j| ≤ B := by have := mem_Ioc.1 hj; have := hn.LB.2; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [← E2_sub]
    have c := E2_cs (fun w w' => atR κ e j (lay f j) w w') fun w w' => atR (U := U) (V := V) κ e j (fun X Y => ψ X Y - π X Y) w w'
    rw [lay_sq] at c
    refine le_trans (le_of_eq ?_) (c.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dis2_pop hn.toNum nr t cU cV ha hU hV hQ hj')) (Real.sqrt_nonneg _)))
    congr 1; unfold E2 atR
    refine expect_congr rfl fun w _ => expect_congr rfl fun w' _ => ?_
    ring
  have lin : MM U V f κ e B L (gd d fun y => g y + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g y) = MM U V f κ e B L (gd d g) + (r - 1) * MM U V f κ e B L π := by
    unfold MM
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← E2_mul, ← E2_add]
    unfold E2 atR
    refine expect_congr rfl fun w _ => expect_congr rfl fun w' _ => ?_
    simp only [π, gd]; ring
  rw [lin]
  have b0 : (0 : ℝ) ≤ r - 1 := by linarith
  have d2 : |((r : ℝ) - 1) * (MM U V f κ e B L ψ - MM U V f κ e B L π)| ≤ (r - 1) * (32 * D * √(E42 a B₁ B₂ B₃ ε Q)) := by
    rw [abs_mul, abs_of_nonneg b0]; gcongr
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add main d2))
  congr 1; ring

end Last.Sc
