module

public import FixedProof.Scores.Split43a
public import FixedProof.Compose.GaussianConvolution

@[expose] public section

open Finset
open scoped BigOperators

namespace Last.Sc

variable {α : Type*} [DecidableEq α]
variable {U V : Finset α} {B L κ e R : ℤ} {p₁ : ℝ} {r : ℕ}
variable {f : ℤ → Finset α → Finset α → Prop}
variable {d : α → ℝ} {g g1 g2 : ℝ → ℝ}
variable {A₀ B₁ B₂ B₃ D ε a β : ℝ}

/-- The layer average is linear in the scalar score test. -/
theorem MM_test_sub (φ ψ : ℝ → ℝ) (k : ℝ) :
    MM U V f κ e B L (gd d fun y => φ y - k * ψ y) =
      MM U V f κ e B L (gd d φ) - k * MM U V f κ e B L (gd d ψ) := by
  unfold MM
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← E2_mul, ← E2_sub]
  apply congrArg (E2 U V)
  funext w w'
  unfold atR gd
  ring

set_option maxHeartbeats 1500000 in
/-- Convert a Gaussian signed-slack estimate into absolute slack on the support
of a compact test. The error terms are the positive-part, partner, and layer
bounds, respectively. -/
theorem compact_slack_from_means {a : ℝ} (ha : 0 ≤ a) (ψ u φ₂ : ℝ → ℝ)
    {k Epos E₄₃ E_M : ℝ} (A0 : 0 ≤ A₀) (hk : 0 < k)
    (cap : ∀ x, ψ x ≤ A₀) (support : ∀ x, 2 < |x| → ψ x = 0)
    (Z : Od U → Od V → ℝ) (Y : Od U → Od V → ℝ)
    (hpos : E2 U V (fun w w' => max (Z w w') 0) ≤ Epos)
    (h₄₃ : |E2 U V (fun w w' => Z w w' * Real.exp (-a * (Y w w') ^ 2)) -
        MM U V f κ e B L (gd d u)| ≤ E₄₃)
    (hM : MM U V f κ e B L (gd d φ₂) -
        k * MM U V f κ e B L (gd d u) ≤ E_M) :
    E2 U V (fun w w' => ψ (Y w w') * |Z w w'|) ≤
      (A₀ * Real.exp (4 * a)) *
        (-MM U V f κ e B L (gd d φ₂) / k + E_M / k + 2 * Epos + E₄₃) := by
  let G := fun w w' => Real.exp (-a * (Y w w') ^ 2)
  have g1 (w w') : G w w' ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))
  have signed := (abs_le.mp h₄₃).1
  have layer : (MM U V f κ e B L (gd d φ₂) - E_M) / k ≤
      MM U V f κ e B L (gd d u) := by
    apply (div_le_iff₀ hk).2
    linarith only [hM]
  rw [sub_div] at layer
  have gaussian : E2 U V (fun w w' => G w w' * |Z w w'|) ≤
      -MM U V f κ e B L (gd d φ₂) / k + E_M / k + 2 * Epos + E₄₃ := by
    calc
      _ ≤ E2 U V (fun w w' => 2 * max (Z w w') 0 - Z w w' * G w w') := by
        apply E2_mono
        intro w w'
        rcases le_total 0 (Z w w') with h | h
        · rw [abs_of_nonneg h, max_eq_left h]
          nlinarith [mul_le_mul_of_nonneg_right (g1 w w') h]
        · rw [abs_of_nonpos h, max_eq_right h]
          ring_nf
          exact le_rfl
      _ = 2 * E2 U V (fun w w' => max (Z w w') 0) -
          E2 U V (fun w w' => Z w w' * G w w') := by rw [E2_sub, E2_mul]
      _ ≤ _ := by
        change -E₄₃ ≤ E2 U V (fun w w' => Z w w' * G w w') - _ at signed
        rw [neg_div]
        linarith
  calc
    _ ≤ E2 U V (fun w w' => (A₀ * Real.exp (4 * a)) * (G w w' * |Z w w'|)) := by
      apply E2_mono
      intro w w'
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Comp.compact_le_gaussian ψ A0 ha cap support _) (abs_nonneg _)
    _ ≤ _ := by
      rw [E2_mul]
      exact mul_le_mul_of_nonneg_left gaussian (by positivity)

set_option maxHeartbeats 1000000 in
/-- The absolute-slack step, using the two-set versions of Lemmas 39 and 43(a).
The smoothing argument supplies the layer-mean bound in the hypothesis. -/
theorem slack_of_layer_bound (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R)
    (hc : NoCover r U V B κ e f) (hUV : U.card ≤ 2 * V.card) (hD1 : 1 ≤ D)
    (hDM : D ≤ U.card) (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    (hU0 : 0 < U.card) (nr : Near U V r B κ e ε)
    (t : Tame g g1 g2 B₁ B₂ B₃) (g0 : ∀ x, 0 ≤ g x) (bd : ∀ x, g x ≤ A₀)
    (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    (ha : 0 ≤ a) (hU : ∀ x ∈ U, |d x| ≤ a) (hV : ∀ x ∈ V, |d x| ≤ a)
    {Q : ℝ} (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q)
    (hβ : 0 < β) (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j))
    (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j)))
    (φ₂ : ℝ → ℝ) {k E : ℝ} (hk : 0 < k)
    (hM : MM U V f κ e B L (gd d φ₂) -
        k * MM U V f κ e B L (gd d fun y =>
          g y + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g y) ≤ E) :
    E2 U V (fun w w' => gd d g (XT f κ e B L w w') (YT f κ e B L w w') *
        |(co f κ e B L w w' : ℝ) -
          FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')|) ≤
    -MM U V f κ e B L (gd d φ₂) / k + E / k +
      2 * A₀ * (2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card)) +
      (128 * r * D ^ 2 * (β * (5 * B₁ * √Q + 10 * B₂ * Q)) +
        2048 * r * A₀ * D ^ 2 / (p₁ ^ 4 * U.card) +
        3072 * r * D ^ 2 * (2 * B₁ * √(β * Q)) / (p₁ ^ 2 * √U.card) +
        (r - 1) * (32 * D * √(E42 a B₁ B₂ B₃ ε Q))) := by
  let gap := fun (w : Od U) (w' : Od V) => (co f κ e B L w w' : ℝ) -
    FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')
  let test := fun (w : Od U) (w' : Od V) => gd d g (XT f κ e B L w w') (YT f κ e B L w w')
  have A0 : 0 ≤ A₀ := (g0 0).trans (bd 0)
  have h39 := (Last.lemma39 h hn.toNum hc hD1 hDM hD).1
  have h43 := Last.Sc.lemma43a h hn hUV hD1 hD hU0 nr t
    (fun x => by rw [abs_of_nonneg (g0 x)]; exact bd x) cU cV ha hU hV hQ hβ hβ1 hβ2
  change E2 U V (fun w w' => max (gap w w') 0) ≤ _ at h39
  change |E2 U V (fun w w' => gap w w' * test w w') - _| ≤ _ at h43
  have h₁ := (abs_le.mp h43).1
  have hm : (MM U V f κ e B L (gd d φ₂) - E) / k ≤
      MM U V f κ e B L (gd d fun y => g y + (r - 1) *
        Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) g y) := by
    apply (div_le_iff₀ hk).2
    linarith only [hM]
  rw [sub_div] at hm
  change E2 U V (fun w w' => test w w' * |gap w w'|) ≤ _
  calc
    _ ≤ E2 U V (fun w w' => (2 * A₀) * max (gap w w') 0 - gap w w' * test w w') := by
      apply E2_mono
      intro w w'
      have id' : |gap w w'| = 2 * max (gap w w') 0 - gap w w' := by
        rcases le_total 0 (gap w w') with hpos | hneg
        · rw [abs_of_nonneg hpos, max_eq_left hpos]; ring
        · rw [abs_of_nonpos hneg, max_eq_right hneg]; ring
      rw [id']
      have hb : test w w' ≤ A₀ := bd _
      nlinarith [mul_le_mul_of_nonneg_right hb (le_max_right (gap w w') 0)]
    _ = 2 * A₀ * E2 U V (fun w w' => max (gap w w') 0) -
        E2 U V (fun w w' => gap w w' * test w w') := by rw [E2_sub, E2_mul]
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left h39 (show 0 ≤ 2 * A₀ by positivity)
      rw [neg_div]
      linarith

end Last.Sc
