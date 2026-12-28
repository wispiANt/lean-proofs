module

public import FixedProof.Scores.Split43a

@[expose] public section

/-! The normal approximation from the scores library, with the density error kept at the rank
where it is incurred so that the long clip does not enter every term. -/

open Finset MeasureTheory LastTools
open scoped BigOperators Classical

namespace Last.Sc
variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}
variable {d : α → ℝ} {g g1 g2 : ℝ → ℝ} {A₀ B₁ B₂ B₃ ε a Q Q' : ℝ}

/-- **Lemma 42 for one function**, along the chain -/
theorem dis2_pop_at (hn : Num r U.card V.card B L κ e p₁ R) (t : Tame g g1 g2 B₁ B₂ B₃) (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    (ha : 0 ≤ a) (hU : ∀ x ∈ U, |d x| ≤ a) (hV : ∀ x ∈ V, |d x| ≤ a) (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q') {j : ℤ} (hj : |j| ≤ B) (nr : Near U V r |j| κ e ε) :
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
  rw [Int.cast_abs] at ku ev
  obtain ⟨jl, ju⟩ := abs_le.mp (le_refl |(j : ℝ)|)
  have j0 := abs_nonneg (j : ℝ)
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

/-- Lemma 43(a) with its Gaussian approximation error summed at the individual ranks. -/
theorem lemma43a_by_rank (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hU0 : 0 < U.card) {εj : ℤ → ℝ} (nr : ∀ j, |j| ≤ B → Near U V r |j| κ e (εj j))
    (t : Tame g g1 g2 B₁ B₂ B₃) (bd : ∀ x, |g x| ≤ A₀) (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    (ha : 0 ≤ a) (hU : ∀ x ∈ U, |d x| ≤ a) (hV : ∀ x ∈ V, |d x| ≤ a) (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q)
    {β : ℝ} (hβ : 0 < β) (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    |E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) *
        gd d g (XT f κ e B L w w') (YT f κ e B L w w')) -
      MM U V f κ e B L (gd d fun y => g y + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g y)| ≤
      128 * r * D ^ 2 * (β * (5 * B₁ * √Q + 10 * B₂ * Q)) + 2048 * r * A₀ * D ^ 2 / (p₁ ^ 4 * U.card) +
        3072 * r * D ^ 2 * (2 * B₁ * √(β * Q)) / (p₁ ^ 2 * √U.card) + (r - 1) * ((∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * √(E42 a B₁ B₂ B₃ (εj j) Q))) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have qU : 0 ≤ ∑ x ∈ U, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have qV : 0 ≤ ∑ x ∈ V, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs : Smo g g1 A₀ B₁ B₂ := ⟨bd, t.b1, fun x y => t.lip0 y x, fun x y => taylor_quad t.d1 t.d2 t.b2 x y⟩
  have main := prod43 h hn hUV hD1 hD hU0 (soft_smooth hn.toNum ⟨cU, cV, by linarith, by linarith⟩ hs hβ hβ1 hβ2 (Q := Q))
  set ψ := dis2 U V (pI U κ 0).card (pO V e 0).card (gd d g)
  set π := gd d (Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g)
  have diff : |MM U V f κ e B L ψ - MM U V f κ e B L π| ≤ (∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * √(E42 a B₁ B₂ B₃ (εj j) Q)) := by
    unfold MM
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj' : |j| ≤ B := by have := mem_Ioc.1 hj; have := hn.LB.2; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [← E2_sub]
    have c := E2_cs (fun w w' => atR κ e j (lay f j) w w') fun w w' => atR (U := U) (V := V) κ e j (fun X Y => ψ X Y - π X Y) w w'
    rw [lay_sq] at c
    refine le_trans (le_of_eq ?_) (c.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dis2_pop_at hn.toNum t cU cV ha hU hV hQ hj' (nr j hj'))) (Real.sqrt_nonneg _)))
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
  have d2 : |((r : ℝ) - 1) * (MM U V f κ e B L ψ - MM U V f κ e B L π)| ≤ (r - 1) * ((∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * √(E42 a B₁ B₂ B₃ (εj j) Q))) := by
    rw [abs_mul, abs_of_nonneg b0]; gcongr
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add main d2))
  congr 1; ring


end Last.Sc
