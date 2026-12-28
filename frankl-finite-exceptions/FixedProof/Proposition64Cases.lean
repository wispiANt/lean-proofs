module

public import FixedProof.FinishSigns
public import FixedProof.Clip

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- The nonvanishing-scale deduction in Proposition 64. The three
comparisons use a common finite error budget in units of 1 + h S². -/
theorem proposition64_step_nonvanishing {r n m d K J D : ℕ} {h δ₀ ε e C β κ Ψ G V : ℝ}
    {F : Finset (Finset (Fin n))} (c : Fin n → ℝ)
    (hm : m ≤ n) (mono : MonoSides m c) (e0 : 0 < e) (e1 : e ≤ 1 / 8)
    (C0 : 0 ≤ C) (β0 : 0 < β) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (v0 : 0 < v r)
    (Jmin : D * transition r m d K F δ₀ ≤ J)
    (Jwidth : (((r - 1) * J : ℕ) : ℝ) * HH h m ≤ 1)
    (yes : ∀ x, Sc.ysign m c x ≤ 1)
    (budget : e * (1 + 4 * C) ≤ ε / 4) :
    let S : ℝ := transition r m d K F δ₀
    let H := h * S ^ 2
    let η := e * β / (8 * (1 + β))
    let E := η * (1 + H)
    let cost := h * (∑ x, cap m e c x * c x)
    β ≤ H →
    normSq c ≤ C * S ^ 2 →
    normSq (fun x => proj m (fun σ => (cutoff r m d K J F σ : ℝ)) (start n m d K) x - c x) ≤
      ε / 4 * S ^ 2 →
    Ψ - κ * G ≤ -(1 - κ) * cost + E →
    G ≤ -cost + E →
    -(h / v r) * V - E ≤ Ψ →
    V ≤ v r * (normSq c + (e / 2) * S ^ 2) →
    StepAt r n m d K h F δ₀ ε D := by
  intro S H η E cost large normc near curve upper lower moment
  have H0 : 0 < H := β0.trans_le large
  have h0 : 0 < h := pos_of_mul_pos_left H0 (sq_nonneg S)
  have E0 : 0 ≤ E := by dsimp [E, η]; positivity
  have bE : E ≤ e * H / 8 := by
    have b : β * (1 + H) ≤ (1 + β) * H := by linarith only [large]
    have b' := (mul_le_mul_of_nonneg_left b e0.le)
    dsimp [E, η]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    calc
      _ = e * (β * (1 + H)) / (1 + β) := by field_simp <;> ring
      _ ≤ e * ((1 + β) * H) / (1 + β) :=
        div_le_div_of_nonneg_right b' (by positivity)
      _ = _ := by field_simp
  have bκ : κ * E ≤ E := mul_le_of_le_one_left E0 κ1
  have bV : (h / v r) * V ≤ h * (normSq c + e / 2 * S ^ 2) := by
    refine (mul_le_mul_of_nonneg_left moment (by positivity)).trans_eq ?_
    field_simp
  have lower' : -((h / v r) * V) - E ≤ Ψ := by linarith only [lower]
  have bald := Curved.eliminate κ0 curve upper lower'
  have capBound : ∑ x, cap m e c x * c x ≤ normSq c + e * S ^ 2 := by
    apply le_of_mul_le_mul_left _ h0
    change cost ≤ h * (normSq c + e * S ^ 2)
    have e' : h * (normSq c + e * S ^ 2) =
        h * (normSq c + e / 2 * S ^ 2) + (e * H / 8) * 4 := by dsimp [H]; ring
    rw [e']
    linarith only [bald, bV, bE, bκ, E0]
  exact step_at_of_cap_tilt c hm mono e0 e1 Jmin Jwidth normc
    (fun x => (yes x).trans (by linarith only [e0])) budget capBound near

/-- The last deduction in the vanishing-scale case of Proposition 64.
The normalized vector itself may be used as both vectors in Lemma 46. -/
theorem proposition64_step_vanishing {r n m d K J D : ℕ} {h δ₀ ε C τ : ℝ}
    {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (hm : m ≤ n) (mono : MonoSides m c)
    (Jmin : D * transition r m d K F δ₀ ≤ J)
    (Jwidth : (((r - 1) * J : ℕ) : ℝ) * HH h m ≤ 1)
    (τ0 : 0 < τ) (budget : τ * (2 + 16 * C ^ 2) ≤ ε / 4)
    (yes : ∀ x, Sc.ysign m c x ≤ 1) (low : ∀ x, -C ≤ Sc.ysign m c x) :
    let S : ℝ := transition r m d K F δ₀
    1 ≤ S →
    normSq (fun x => proj m (fun σ => (cutoff r m d K J F σ : ℝ)) (start n m d K) x - c x) ≤
      ε / 4 * S ^ 2 →
    (∑ x, (c x - round (c x)) ^ 2) ≤ τ * S ^ 2 →
    (∀ g ⊆ inside n m, τ * S ^ 2 ≤ (g.card : ℝ) → -(1 / 16) * g.card ≤ ∑ x ∈ g, Sc.ysign m c x) →
    (∀ g ⊆ (inside n m)ᶜ, τ * S ^ 2 ≤ (g.card : ℝ) → -(1 / 16) * g.card ≤ ∑ x ∈ g, Sc.ysign m c x) →
    StepAt r n m d K h F δ₀ ε D := by
  intro S S1 near round pin pout
  have S0 : 0 < S := by linarith
  have u := side_prescription_tail c c (show 0 < τ * S ^ 2 by positivity) low pin pout
  have eq : normSq (fun x => c x - c x) = 0 := by simp [normSq]
  rw [eq, mul_zero, add_zero] at u
  refine step_at_of_rounding hm mono (fun x => (yes x).trans (by norm_num)) Jmin Jwidth ?_ near
  rw [eq, mul_zero, add_zero]
  have h := mul_le_mul_of_nonneg_right budget (sq_nonneg S)
  nlinarith only [round, u, h]

end Last
