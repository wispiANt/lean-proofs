module

public import FixedProof.Compose.Slack
public import FixedProof.Compose.ExceptionalSlack
public import FixedProof.Compose.RankApprox
public import FixedProof.Compose.GaussianTame

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last.Sc

variable {α : Type*} [DecidableEq α]
variable {U V : Finset α} {B L κ e R : ℤ} {p₁ : ℝ} {r : ℕ}
variable {f : ℤ → Finset α → Finset α → Prop}

noncomputable def positiveSlackError (r : ℕ) (M : ℕ) (B L R : ℤ)
    (p₁ D ε εrow : ℝ) : ℝ :=
  ((2 : ℕ) : ℝ) ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * M) +
    (((96 : ℕ) : ℝ) * r ^ 2 * B * (1 + ((2 : ℕ) : ℝ) * B) * √ε / (p₁ ^ 4 * M) + (R : ℝ) ^ 2 * ε) +
    r * L * εrow

noncomputable def slackPartnerError (a B₁ B₂ B₃ ε Q : ℝ) : ℝ :=
  ((8 : ℕ) : ℝ) * ((a * (((64 : ℕ) : ℝ) * B₂ * √Q + ((8 : ℕ) : ℝ) * B₃ * Q)) ^ 2 +
    B₁ ^ 2 * (((6 : ℕ) : ℝ) * ε) ^ 2 * Q +
    B₂ ^ 2 * (1 + ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) * a ^ 2 * Q +
    B₂ ^ 2 * (((6 : ℕ) : ℝ) * ε) ^ 2 * Q ^ 2)

noncomputable def signedSlackError (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop)
    (κ e B L : ℤ) (r : ℕ) (D β p₁ B₁ B₂ B₃ w Q : ℝ) (εj : ℤ → ℝ) : ℝ :=
  ((128 : ℕ) : ℝ) * r * D ^ 2 * (β * (((5 : ℕ) : ℝ) * B₁ * √Q + ((10 : ℕ) : ℝ) * B₂ * Q)) +
    ((2048 : ℕ) : ℝ) * r * D ^ 2 / (p₁ ^ 4 * U.card) +
    ((3072 : ℕ) : ℝ) * r * D ^ 2 * (((2 : ℕ) : ℝ) * B₁ * √(β * Q)) / (p₁ ^ 2 * √U.card) +
    (r - 1) * (∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * √(slackPartnerError w B₁ B₂ B₃ (εj j) Q))

/-- Convert a layer-mean comparison to the weighted absolute slack, retaining
the error of the normal approximation separately at each rank. -/
theorem compact_slack_rank_bound (h : Nest V B L f)
    (hn : NumO r U.card V.card B L κ e p₁ R)
    (hUV : U.card ≤ 2 * V.card) (hU0 : 0 < U.card)
    {D ε εrow : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ U.card)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    (ε0 : 0 ≤ ε) (Good : Finset α → Finset α → Prop)
    (hrow : E2 U V (fun w w' => ii (¬ Good (XT f κ e B L w w') (YT f κ e B L w w'))) ≤ εrow)
    (hcross : ∀ (w : Od U) (w' : Od V), Good (XT f κ e B L w w') (YT f κ e B L w w') →
      ∀ c c' : ℕ, c + c' = r - 3 → ∀ z : ℤ, |z| ≤ (c + 1) * B →
        E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w')
          (fun v v' => ii (Pre f κ e c z v v' ∧
            Suf f κ e c' (-co f κ e B L w w' + 1 - z) v v')) ≤ ε)
    {εj : ℤ → ℝ} (near : ∀ j, |j| ≤ B → Near U V r |j| κ e (εj j))
    {d : α → ℝ} (cU : ∑ x ∈ U, d x = 0) (cV : ∑ x ∈ V, d x = 0)
    {w : ℝ} (hw : 0 ≤ w) (bdU : ∀ x ∈ U, |d x| ≤ w) (bdV : ∀ x ∈ V, |d x| ≤ w)
    {Q β : ℝ} (hQ : ∑ x ∈ U, d x ^ 2 + ∑ x ∈ V, d x ^ 2 = Q)
    (hβ : 0 < β) (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j))
    (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j)))
    {a : ℝ} (ha : 0 < a) (g φ₂ : ℝ → ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (cap : ∀ x, g x ≤ A₀) (support : ∀ x, 2 < |x| → g x = 0)
    {dg d₂g : ℝ → ℝ} {B₁ B₂ B₃ k E : ℝ} (hk : 0 < k)
    (tame : Tame (fun x => Real.exp (-a * x ^ 2)) dg d₂g B₁ B₂ B₃)
    (hM : MM U V f κ e B L (gd d φ₂) -
      k * MM U V f κ e B L (gd d fun x =>
        Real.exp (-a * x ^ 2) + (r - 1) *
          Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) (fun y => Real.exp (-a * y ^ 2)) x) ≤ E) :
    E2 U V (fun w w' => gd d g (XT f κ e B L w w') (YT f κ e B L w w') *
      |(co f κ e B L w w' : ℝ) -
        FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')|) ≤
      (A₀ * Real.exp (4 * a)) *
        (-MM U V f κ e B L (gd d φ₂) / k + E / k +
          2 * positiveSlackError r U.card B L R p₁ D ε εrow +
          signedSlackError U V f κ e B L r D β p₁ B₁ B₂ B₃ w Q εj) := by
  let ψ := fun x : ℝ => Real.exp (-a * x ^ 2)
  let u := fun x => ψ x + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) ψ x
  have ψ₁ (x : ℝ) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)
  have h39 := Last.lemma39_exception h hn.toNum hD1 hDM hD ε0 Good hrow hcross
  have h43 := lemma43a_by_rank h hn hUV hD1 hD hU0 near tame ψ₁ cU cV hw bdU bdV hQ hβ hβ1 hβ2
  let Z := fun (w : Od U) (w' : Od V) => (co f κ e B L w w' : ℝ) -
    FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')
  let Y := fun (w : Od U) (w' : Od V) => gd d id (XT f κ e B L w w') (YT f κ e B L w w')
  refine compact_slack_from_means ha.le g u φ₂ hA₀ hk cap support Z Y ?_ ?_ hM
  · simpa only [positiveSlackError, Nat.cast_ofNat] using h39
  · simpa only [signedSlackError, slackPartnerError, E42, Nat.cast_ofNat, mul_one, Z, Y, gd, id_eq, u, ψ] using h43

end Last.Sc
