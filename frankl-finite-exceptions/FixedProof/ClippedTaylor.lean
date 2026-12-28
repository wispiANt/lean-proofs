module

public import FixedProof.UniformTaylor
public import FixedProof.RowResidualBudget
public import FixedProof.Scores.OddB
public import FixedProof.Greedy.Defs

@[expose] public section

open Finset Last

namespace Nonlinear

variable {r n m d K B L : ℕ}

private theorem scaled_avg_eq (P : ℝ) (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ σ : sides n m, (P / Fintype.card (sides n m)) * F σ.1) = P * avg n m F := by
  unfold avg
  rw [← mul_sum]
  ring

theorem curve_weight_eq (lam y : ℝ) : Curved.weight lam y = Sc.phi lam y := by
  unfold Curved.weight Sc.phi
  congr 1
  ring

theorem curve_primitive_eq (lam z : ℝ) : Curved.primitive lam z = Sc.psi lam z := by
  unfold Curved.primitive Sc.psi
  simp only [curve_weight_eq]

/-- Lemma 43(b) at the actual central score, in the normalization used by
the finite Taylor estimate. -/
theorem clipped_odd_drift {c : Fin n → ℝ} {lam A : ℝ}
    (hmn : m ≤ n) (hm : 0 < m) (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (hc : Centred m c) (hcb : ∀ x, |c x| ≤ A) :
    let P := √(m : ℝ)
    let Z := fun σ => lin c (chain m d σ K)
    P * avg n m (fun σ => Curved.primitive lam (Z σ / P) -
      (Z σ / P) * Curved.weight lam (Z σ / P)) ≤ 720 * lam * A * normSq c / P ^ 2 := by
  intro P Z
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have h := Sc.lemma43b_odd hmn hlam P0 hA hc hcb (start n m d K)
  refine (le_of_eq ?_).trans ((le_abs_self _).trans h)
  rw [← avg_mul]
  apply avg_congr
  intro σ _
  dsimp [Z]
  rw [curve_primitive_eq, curve_weight_eq, chain_eq]
  field_simp

set_option maxHeartbeats 600000 in
/-- Taylor comparison for the actual cutoff on the central chain, with
the row charge already transported to the common uniform law. -/
theorem clipped_taylor {c : Fin n → ℝ} (f : Test n m d K B L)
    {lam C₀ C₁ δ tail κ A S M M₆ J₆ E₄ shift compErr : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n) (hS0 : 0 ≤ S) (hS : S ≤ √(m : ℝ))
    (hlam : 0 ≤ lam) (hC₀ : 8 * lam ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hδ : 0 ≤ δ) (hδ' : 2 * δ ≤ 1) (hband : 3 * ((r : ℝ) - 1) * δ ≤ 1)
    (htail : 0 ≤ tail) (hA : 0 ≤ A) (hc : Centred m c) (hcb : ∀ x, |c x| ≤ A)
    (hM₆ : 0 ≤ M₆) (hJ₆ : 0 ≤ J₆) (hE₄ : 0 ≤ E₄)
    (rowScore rowError : Fin r → ℝ) :
    let P := √(m : ℝ)
    let y := fun σ => lin c (chain m d σ K) / P
    let z := fun σ => (f.cut σ : ℝ) / P
    P * avg n m (fun σ => Curved.moment lam C₁ (y σ) (z σ - y σ)) ≤ M →
    avg n m (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1) ≤ E₄ / P ^ 6 →
    avg n m (fun σ => |(f.cut σ : ℝ)| ^ 6) ≤ M₆ * S ^ 6 →
    avg n m (fun σ => |lin c (chain m d σ K)| ^ 6) ≤ J₆ * S ^ 6 →
    (∀ j, P * avg n m (fun σ => uniformCharge lam C₀ C₁ δ tail (y σ) (z σ)) ≤
      rowScore j + rowError j) →
    (r : ℝ) * avg n m (fun σ => (f.cut σ : ℝ) *
      (Curved.weight lam (y σ) - κ * Real.exp (-2 * lam * (y σ) ^ 2))) +
        (∑ j, rowScore j) ≤ shift + compErr →
    P * avg n m (fun σ => Sc.psi lam (z σ)) -
      κ * avg n m (fun σ => (f.cut σ : ℝ) * Real.exp (-2 * lam * (y σ) ^ 2)) ≤
        shift / r + (compErr + ∑ j, rowError j) / r +
        720 * lam * A * normSq c / P ^ 2 + Curved.cost lam C₁ ((r : ℝ) - 1) * δ * M +
        √(E₄ * (64 * lam ^ 2 * (M₆ + J₆))) / P ^ 2 + tail * M := by
  intro P y z moment rare sixthT sixthZ transport reading
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have b0 : 0 ≤ (r : ℝ) - 1 := by linarith only [(Nat.one_le_cast.mpr hr : (1 : ℝ) ≤ r)]
  let J := 64 * lam ^ 2 * (M₆ + J₆)
  have J0 : 0 ≤ J := by positivity
  have ρ : S / P ≤ 1 := (div_le_one P0).mpr hS
  have sixth := row_exceptional_sixth (n := n) (m := m) (fun σ => (f.cut σ : ℝ))
    (fun σ => lin c (chain m d σ K)) hlam P0 sixthT sixthZ
  have sixth' : avg n m (fun σ =>
      (lam / 2 * (2 * |y σ| + |z σ - y σ|) * (z σ - y σ) ^ 2) ^ 2) ≤ J :=
    sixth.trans (mul_le_of_le_one_right J0 (pow_le_one₀ (div_nonneg hS0 P0.le) ρ))
  let p : sides n m → ℝ := fun _ => P / Fintype.card (sides n m)
  let ys : sides n m → ℝ := fun σ => y σ.1
  let es : sides n m → ℝ := fun σ => z σ.1 - y σ.1
  let tilt := κ * avg n m (fun σ => (f.cut σ : ℝ) * Real.exp (-2 * lam * (y σ) ^ 2))
  have hsum (F : Equiv.Perm (Fin n) → ℝ) :
      (∑ σ : sides n m, p σ * F σ.1) = P * avg n m F := scaled_avg_eq P F
  have hsum' (F : Equiv.Perm (Fin n) → ℝ) :
      P * avg n m F = avg n m (fun σ => P * F σ) := (avg_mul P F).symm
  have odd := clipped_odd_drift (d := d) (K := K) hmn hm hlam hA hc hcb
  have prob := scaled_exceptional_budget (prob := P * (E₄ / P ^ 6)) (N := P * J)
    P0 hE₄ J0 (by positivity) le_rfl le_rfl
  have hz (σ : Equiv.Perm (Fin n)) : y σ + (z σ - y σ) = z σ := by ring
  have hlinear : (∑ σ : sides n m, p σ * (ys σ + es σ) * Curved.weight lam (ys σ)) - tilt =
      avg n m (fun σ => (f.cut σ : ℝ) *
        (Curved.weight lam (y σ) - κ * Real.exp (-2 * lam * (y σ) ^ 2))) := by
    simp_rw [mul_assoc]
    dsimp only [tilt]
    rw [hsum (fun σ => (y σ + (z σ - y σ)) * Curved.weight lam (y σ)), hsum',
      ← avg_mul, ← avg_sub]
    apply avg_congr
    intro σ _
    rw [hz]
    dsimp [z]
    field_simp [P0.ne'] <;> ring
  have read : (r : ℝ) * ((∑ σ : sides n m, p σ *
      (ys σ + es σ) * Curved.weight lam (ys σ)) - tilt) + (∑ j, rowScore j) ≤ shift + compErr := by
    rw [hlinear]
    exact reading
  have rare' : (∑ σ : sides n m, if |es σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else p σ) ≤
      P * (E₄ / P ^ 6) := by
    have eq : (∑ σ : sides n m, if |es σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else p σ) =
        P * avg n m (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1) := by
      rw [← hsum (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1)]
      apply sum_congr rfl
      intro σ _
      dsimp only [es]
      split <;> simp_all
    exact eq.le.trans (mul_le_mul_of_nonneg_left rare P0.le)
  have step := finite_taylor_after_row_average (M := M)
    (drift := 720 * lam * A * normSq c / P ^ 2) hr (univ : Finset (sides n m))
    p ys es rowScore rowError hlam hC₀ hC₁ b0 hδ hδ' hband htail
    (fun _ _ => by dsimp [p]; positivity)
    (by rw [hsum (fun σ => Curved.moment lam C₁ (y σ) (z σ - y σ))]; exact moment)
    (by rw [hsum (fun σ => Curved.primitive lam (y σ) -
        y σ * Curved.weight lam (y σ))]; exact odd)
    (fun j => by
      rw [hsum (fun σ => uniformCharge lam C₀ C₁ δ tail (y σ) (y σ + (z σ - y σ)))]
      simpa only [hz] using transport j)
    read
    rare'
    (by
      rw [hsum (fun σ => (lam / 2 * (2 * |y σ| + |z σ - y σ|) * (z σ - y σ) ^ 2) ^ 2)]
      exact mul_le_mul_of_nonneg_left sixth' P0.le)
    (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg P)) prob
  rw [hsum (fun σ => Curved.primitive lam (y σ + (z σ - y σ)))] at step
  simpa only [hz, curve_primitive_eq, tilt, J] using step

end Nonlinear
