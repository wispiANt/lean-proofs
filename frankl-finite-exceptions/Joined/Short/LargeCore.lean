module

public import Joined.Short.CutoffSlabTest
public import Joined.Short.RowMoments

@[expose] public section

/-! Finite estimates behind the large-coefficient bound at the start of §28. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

theorem prefix_covariance {n k : ℕ} (hkn : k ≤ n) {c d : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n), score c (orderedPrefix e k) * score d (orderedPrefix e k)) =
      (k : ℝ) * (n - k) / (n * (n - 1)) * ∑ x, c x * d x := by
  rw [uniform_order_prefix hkn (fun X => score c X * score d X)]
  have h := LastTools.smean_mul (M := (univ : Finset (Fin n))) (k := k) (by simpa using hkn) hc d
  simp only [card_univ, Fintype.card_fin] at h
  exact h

variable {a : Parameters} {b : Split a}

/-- The covariance of two centred scores at the rank `0`. -/
theorem row_covariance_lower (hm : b.m ≤ a.n) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N)
    {c d : Fin a.n → ℝ} (hc : CenteredOnParts b c) (hd : CenteredOnParts b d) {κ : ℝ}
    (h₁ : κ ≤ (b.K : ℝ) * (b.m - b.K) / (b.m * (b.m - 1)))
    (h₂ : κ ≤ (b.g : ℝ) * (b.N - b.g) / (b.N * (b.N - 1)))
    (p₁ : 0 ≤ ∑ x, insideCoeff hm c x * insideCoeff hm d x)
    (p₂ : 0 ≤ ∑ x, outsideCoeff hm c x * outsideCoeff hm d x) :
    κ * ∑ x, c x * d x ≤ expectation (univ : Finset (ChainOrders b)) (fun o =>
      score c ((chainOfOrders o).row 0) * score d ((chainOfOrders o).row 0)) := by
  obtain ⟨hI, hO⟩ := hc
  obtain ⟨hI', hO'⟩ := hd
  rw [← sum_insideCoeff hm] at hI hI'
  rw [compl_eq_univ_sdiff, ← sum_outsideCoeff hm] at hO hO'
  have e₃ : ((b.K : ℤ) + 0).toNat = b.K := by omega
  have e₄ : ((b.g : ℤ) - 0).toNat = b.g := by omega
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm c) (orderedPrefix e b.K)
  let U' (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm d) (orderedPrefix e b.K)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm c) (orderedPrefix e b.g)
  let V' (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm d) (orderedPrefix e b.g)
  have hU : (𝔼 e, U e * U' e) = _ := prefix_covariance hK hI
  have hV : (𝔼 e, V e * V' e) = _ := prefix_covariance hg hO
  have z₁ : (𝔼 e, U e) = 0 := prefix_mean_zero hK hI
  have z₂ : (𝔼 e, U' e) = 0 := prefix_mean_zero hK hI'
  have he : (fun o : ChainOrders b => score c ((chainOfOrders o).row 0) *
      score d ((chainOfOrders o).row 0)) = fun o =>
      (U o.1 * U' o.1 + V o.2 * V' o.2) + (U o.1 * V' o.2 + U' o.1 * V o.2) := by
    funext o
    rw [chain_score hm, chain_score hm, e₃, e₄]
    change (U o.1 + V o.2) * (U' o.1 + V' o.2) = _
    ring
  have hsum : ∑ x, c x * d x = ∑ x, insideCoeff hm c x * insideCoeff hm d x +
      ∑ x, outsideCoeff hm c x * outsideCoeff hm d x := by
    have e₁ := sum_insideCoeff hm (fun x => c x * d x)
    have e₂ := sum_outsideCoeff hm (fun x => c x * d x)
    simp only [insideCoeff, outsideCoeff] at e₁ e₂ ⊢
    rw [e₁, e₂, add_comm, sum_sdiff (subset_univ _)]
  rw [he, expectation_add', expectation_add', expectation_add',
    expectation_fst (fun e => U e * U' e), expectation_snd (fun e => V e * V' e),
    chain_expectation_mul U V', chain_expectation_mul U' V, z₁, z₂, hU, hV, hsum]
  have := mul_le_mul_of_nonneg_right h₁ p₁
  have := mul_le_mul_of_nonneg_right h₂ p₂
  linarith

/-- The mean of a score at the rank `0`. -/
theorem row_mean (hm : b.m ≤ a.n) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N) (f : Fin a.n → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => score f ((chainOfOrders o).row 0)) =
      (b.K : ℝ) / b.m * ∑ x, insideCoeff hm f x + (b.g : ℝ) / b.N * ∑ x, outsideCoeff hm f x := by
  have e₃ : ((b.K : ℤ) + 0).toNat = b.K := by omega
  have e₄ : ((b.g : ℤ) - 0).toNat = b.g := by omega
  have hu {n k : ℕ} (h : k ≤ n) (c : Fin n → ℝ) :
      (𝔼 e : Equiv.Perm (Fin n), score c (orderedPrefix e k)) = (k : ℝ) / n * ∑ x, c x := by
    rw [uniform_order_prefix h (score c)]
    have h := LastTools.smean_linear (M := (univ : Finset (Fin n))) (k := k) (by simpa using h) c
    simp only [card_univ, Fintype.card_fin] at h
    exact h
  have he : (fun o : ChainOrders b => score f ((chainOfOrders o).row 0)) = fun o =>
      score (insideCoeff hm f) (orderedPrefix o.1 b.K) +
        score (outsideCoeff hm f) (orderedPrefix o.2 b.g) := by
    funext o
    rw [chain_score hm, e₃, e₄]; rfl
  rw [he, expectation_add',
    expectation_fst (fun e => score (insideCoeff hm f) (orderedPrefix e b.K)),
    expectation_snd (fun e => score (outsideCoeff hm f) (orderedPrefix e b.g)), hu hK, hu hg]

/-- Young's inequality for the product of the cutoff with a rarely nonzero score. -/
theorem large_core {Ω : Type*} (A : Finset Ω) {U Z R W : Ω → ℝ} {e V w p F ε S Q θ φ : ℝ}
    (hit : Ω → Prop) [DecidablePred hit] (hS : 0 < S) (hθ : 0 < θ) (hφ : 0 < φ)
    (hU : ∀ x, U x = Z x + R x) (hW : ∀ x, ¬ hit x → W x = 0)
    (hQ : Q ≤ expectation A (fun x => Z x * (W x - e)))
    (hV : expectation A (fun x => (W x - e)^2) ≤ V * S^2) (hw : e^2 ≤ w * S^2)
    (hp : density A hit ≤ p) (hF : expectation A (fun x => (U x)^4) ≤ F * S^4)
    (hR : expectation A (fun x => (R x)^2) ≤ ε * S^2) (hA : A.Nonempty) :
    Q ≤ S^2 * (θ * (3 * V + 2 * w + 1 + F) + (φ * F + p / (4 * φ) + w + ε) / (4 * θ)) := by
  have hpt (x : Ω) : Z x * (W x - e) ≤
      (θ * 3 * (W x - e)^2 + 1 / (4 * θ) * (R x)^2 +
        (φ / S^2 / (4 * θ) + θ / S^2) * (U x)^4) +
        (S^2 / (4 * φ) / (4 * θ) * (if hit x then (1 : ℝ) else 0) +
          (2 * θ * e^2 + e^2 / (4 * θ) + θ * S^2)) := by
    have hZ : Z x = U x - R x := by rw [hU]; ring
    have y₁ (u v : ℝ) : u * v ≤ θ * v^2 + 1 / (4 * θ) * u^2 := by
      have h : θ * v^2 + 1 / (4 * θ) * u^2 - u * v = (2 * θ * v - u)^2 / (4 * θ) := by
        field_simp; ring
      have := div_nonneg (sq_nonneg (2 * θ * v - u)) (show 0 ≤ 4 * θ by positivity)
      linarith
    have h₁ : -(R x) * (W x - e) ≤ θ * (W x - e)^2 + 1 / (4 * θ) * (R x)^2 := by
      simpa using y₁ (-(R x)) (W x - e)
    have h₂ : U x * -e ≤ θ * (U x)^2 + 1 / (4 * θ) * e^2 := by
      have := y₁ (-e) (U x)
      rw [neg_sq] at this; linarith
    have h₃ : (U x)^2 ≤ S^2 + 1 / S^2 * (U x)^4 := by
      have h : S^2 + 1 / S^2 * (U x)^4 - (U x)^2 =
          (S^2 - (U x)^2 / 2)^2 / S^2 + 3 / 4 * (U x)^4 / S^2 := by field_simp; ring
      have : 0 ≤ (S^2 - (U x)^2 / 2)^2 / S^2 + 3 / 4 * (U x)^4 / S^2 := by positivity
      linarith
    have h₄ : U x * W x ≤ θ * (2 * (W x - e)^2 + 2 * e^2) + 1 / (4 * θ) *
        (φ / S^2 * (U x)^4 + S^2 / (4 * φ) * (if hit x then (1 : ℝ) else 0)) := by
      by_cases hx : hit x
      · rw [if_pos hx, mul_one]
        have h₅ : (U x)^2 ≤ φ / S^2 * (U x)^4 + S^2 / (4 * φ) := by
          have h : φ / S^2 * (U x)^4 + S^2 / (4 * φ) - (U x)^2 =
              (2 * φ * (U x)^2 - S^2)^2 / (4 * φ * S^2) := by field_simp; ring
          have : 0 ≤ (2 * φ * (U x)^2 - S^2)^2 / (4 * φ * S^2) := by positivity
          linarith
        have h₆ : (W x)^2 ≤ 2 * (W x - e)^2 + 2 * e^2 := by nlinarith [sq_nonneg (W x - 2 * e)]
        refine (y₁ (U x) (W x)).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left h₆ hθ.le
        · exact mul_le_mul_of_nonneg_left h₅ (by positivity)
      · rw [hW x hx, mul_zero, if_neg hx]; positivity
    have h₇ := mul_le_mul_of_nonneg_left h₃ hθ.le
    rw [hZ]
    calc
      _ = U x * W x + -(R x) * (W x - e) + U x * -e := by ring
      _ ≤ _ := add_le_add (add_le_add h₄ h₁) (h₂.trans (add_le_add_left h₇ _))
      _ = _ := by ring
  have hc (t : ℝ) : expectation A (fun _ => t) = t := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul]
    field_simp [show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_pos.ne']
  have h := hQ.trans (expectation_mono' fun x _ => hpt x)
  rw [expectation_add', expectation_add', expectation_add', expectation_add', expectation_mul',
    expectation_mul', expectation_mul', expectation_mul', hc, ← density_eq_expectation] at h
  have k₁ := mul_le_mul_of_nonneg_left hV (show 0 ≤ θ * 3 by positivity)
  have k₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1 / (4 * θ) by positivity)
  have k₃ := mul_le_mul_of_nonneg_left hF (show 0 ≤ φ / S^2 / (4 * θ) + θ / S^2 by positivity)
  have k₄ := mul_le_mul_of_nonneg_left hp (show 0 ≤ S^2 / (4 * φ) / (4 * θ) by positivity)
  have k₅ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * θ + 1 / (4 * θ) by positivity)
  have e₁ : (φ / S^2 / (4 * θ) + θ / S^2) * (F * S^4) = (φ / (4 * θ) + θ) * F * S^2 := by
    field_simp
  rw [e₁] at k₃
  have e₂ : S^2 * (θ * (3 * V + 2 * w + 1 + F) + (φ * F + p / (4 * φ) + w + ε) / (4 * θ)) =
      θ * 3 * (V * S^2) + 1 / (4 * θ) * (ε * S^2) + (φ / (4 * θ) + θ) * F * S^2 +
        S^2 / (4 * φ) / (4 * θ) * p + (2 * θ + 1 / (4 * θ)) * (w * S^2) + θ * S^2 := by
    ring
  rw [e₂]
  have e₃ : (2 * θ + 1 / (4 * θ)) * e^2 = 2 * θ * e^2 + e^2 / (4 * θ) := by ring
  linarith

end WindowShort
