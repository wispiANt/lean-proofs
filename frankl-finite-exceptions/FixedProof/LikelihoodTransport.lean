module

public import FixedProof.LinearReading
public import FixedProof.Transfer

@[expose] public section

open Finset Last
open scoped BigOperators Pointwise

namespace Nonlinear

variable {n m t u d K L r : ℕ}

/-- Changing a quadratic chain observable back to the uniform law uses
the actual likelihood ratio of Lemma 33. The observable can include a
cutoff indicator, since the bound is pointwise. -/
theorem transport_row_likelihood {φ : Fin n → ℝ} {ε₀ κd β : ℝ}
    (s : Frame r n t u d m K L) (g : Mildly r n t u m φ ε₀ κd β)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    (F E : (Clip r L → Finset (Fin n)) → ℝ)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (fourth : avg n m (fun σ => (E (chainSets n m d K L r σ)) ^ 4) ≤ M ^ 2)
    (bound : ∀ σ ∈ sides n m, |F (chainSets n m d K L r σ)| ≤
      C * (E (chainSets n m d K L r σ)) ^ 2) :
    |dmean n m t u (tilt n m t u φ) (fun σ => F (rowSets n m d K L r D σ)) -
        avg n m (fun σ => F (chainSets n m d K L r σ))| ≤
      C * (√(5 * (10 * (r : ℝ) * κd / ε₀) ^ 2 * normSq φ) * M) := by
  obtain ⟨ρ, _, _, hρ, law⟩ := row_ratio s g hD
  rw [law F]
  let P : sides n m → ℝ := fun _ => 1 / Fintype.card (sides n m)
  have hs (G : Equiv.Perm (Fin n) → ℝ) :
      avg n m G = ∑ σ : sides n m, P σ * G σ.1 := by
    unfold avg P
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro σ _
    ring
  let v := 5 * (10 * (r : ℝ) * κd / ε₀) ^ 2 * normSq φ
  have v0 : 0 ≤ v := by
    unfold v normSq
    positivity
  let T := fun σ : sides n m => chainSets n m d K L r σ.1
  have h := likelihood_replacement (univ : Finset (sides n m)) P
    (fun σ => ρ (T σ)) (fun σ => F (T σ)) (fun σ => E (T σ))
    (fun _ _ => by unfold P; positivity) hC (Real.sqrt_nonneg v) hM
    (by
      rw [Real.sq_sqrt v0]
      exact (hs (fun σ => (ρ (chainSets n m d K L r σ) - 1) ^ 2)).symm.le.trans hρ)
    ((hs (fun σ => E (chainSets n m d K L r σ) ^ 4)).symm.le.trans fourth)
    (fun σ _ => bound σ.1 σ.2)
  have eq : avg n m (fun σ => ρ (chainSets n m d K L r σ) * F (chainSets n m d K L r σ)) =
      ∑ σ : sides n m, P σ * ρ (T σ) * F (T σ) := by
    rw [hs]
    apply sum_congr rfl
    intro σ _
    unfold T
    ring
  rw [eq, hs]
  exact h


/-- The central score and the cutoff are both observables of the clipped
chain. Apply the likelihood bound to a quadratic function of these two
quantities after the designation-dependent weights have been bounded. -/
theorem transport_test_observable {φ c : Fin n → ℝ} {ε₀ κd β : ℝ}
    (s : Frame r n t u d m K L) (g : Mildly r n t u m φ ε₀ κd β)
    (f : Test n m d K ((r - 1) * L) L)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) (p : ℝ → ℝ → ℝ)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hquad : ∀ y z, |p y z| ≤ C * (z - y) ^ 2)
    (fourth : avg n m (fun σ =>
      ((f.cut σ : ℝ) / √m - lin c (chain m d σ K) / √m) ^ 4) ≤ M ^ 2) :
    |dmean n m t u (tilt n m t u φ) (fun σ =>
        p (lin c (σ • rowPos n m d D K) / √m) ((f.rowCut D σ : ℝ) / √m)) -
      avg n m (fun σ => p (lin c (chain m d σ K) / √m) ((f.cut σ : ℝ) / √m))| ≤
      C * (√(5 * (10 * (r : ℝ) * κd / ε₀) ^ 2 * normSq φ) * M) := by
  obtain ⟨Tf, hcut, hrow⟩ := f.cut_fun
  have hL := s.hL
  have hB : 1 ≤ (r - 1) * L := hL.trans s.LB
  let zero : Clip r L := ⟨0, by rw [mem_Ioc]; omega⟩
  have rk : rank K 0 = K := by unfold rank; simp
  have ch (σ : Equiv.Perm (Fin n)) :
      chainSets n m d K L r σ zero = chain m d σ K := by
    change chain m d σ (rank K 0) = _
    rw [rk]
  have ro (σ : Equiv.Perm (Fin n)) :
      rowSets n m d K L r D σ zero = σ • rowPos n m d D K := by
    change σ • rowPos n m d D (rank K 0) = _
    rw [rk]
  let Ψ := fun V : Clip r L → Finset (Fin n) => p (lin c (V zero) / √m) (Tf V / √m)
  let E := fun V : Clip r L → Finset (Fin n) => Tf V / √m - lin c (V zero) / √m
  have h4 : avg n m (fun σ => E (chainSets n m d K L r σ) ^ 4) ≤ M ^ 2 := by
    unfold E
    simpa only [ch, ← hcut] using fourth
  have hΨ (σ : Equiv.Perm (Fin n)) (_ : σ ∈ sides n m) :
      |Ψ (chainSets n m d K L r σ)| ≤ C * E (chainSets n m d K L r σ) ^ 2 := hquad _ _
  have h := transport_row_likelihood s g hD Ψ E hC hM h4 hΨ
  simpa only [Ψ, ch, ro, ← hcut, ← hrow] using h

end Nonlinear
