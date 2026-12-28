module

public import Joined.WindowRepairs.TiltSum

@[expose] public section

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge
open scoped BigOperators Topology

/-- Data for the pool law with `a` rows in the pool. -/
structure PoolData {N : ℕ} (K : ℕ) (I O : Type*) [Fintype I] (v : Fin N → ℝ)
    (l d a τ : ℝ) : Prop where
  ordered : Nonempty (PoolPositions K I O ≃ Fin N)
  cap : ⌊l+l⌋₊ ≤ K
  size : ((K+Fintype.card I:ℕ):ℝ) = a*d
  d_pos : 0 < d
  zero : ∑ i, v i = 0
  norm : d*∑ i, (v i)^2 = (N:ℝ)-1
  bound : ∀ i, |v i| ≤ τ
  part : 5*((K+Fintype.card I:ℕ):ℝ) ≤ 3*N

/-- The quotient in 12.2(b). -/
noncomputable def poolQuot {N : ℕ} (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (l t σ s : ℝ) (U : Finset (Fin N)) : ℝ :=
  ((∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*poolNum K I O v (t/l) n U)/poolMass K I O U)/
    proxy v σ s U

theorem relative_window (a R γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {N K : ℕ} {I : Type u₁} {O : Type u₂}
      [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
      [Nonempty (PoolPositions K I O ≃ Fin N)] (v : Fin N → ℝ) (l s d : ℝ),
      l = γ*a*d → 1 ≤ a → a ≤ a → |s| ≤ R*√(Real.log (1/τ)) → 1 < N → 0 < d → ⌊l+l⌋₊ ≤ K →
      0 < K+Fintype.card I → K+Fintype.card I < N → ⌊l+l⌋₊ ≤ N-(K+Fintype.card I) →
      ((K+Fintype.card I:ℕ):ℝ) = a*d → (∑ i, v i) = 0 → d*(∑ i, (v i)^2) = (N:ℝ)-1 →
      (∀ i, |v i| ≤ τ) → 5*((K+Fintype.card I:ℕ):ℝ) ≤ 3*N →
      ∑ U, poolMass K I O U*|poolQuot K I O v l (-s*d)
        (((K+Fintype.card I:ℕ):ℝ)*(N-(K+Fintype.card I:ℕ))/(N*d)) s U-1|^2 ≤
          D*((C*(1+|s|))^14*τ)^2 := by
  have h := reset_pool_relative_window.{u₁,u₂} a R γ hγ hγ₁ 2 two_pos
  refine ⟨3+|a|+1/γ+2*((2:ℕ):ℝ)+(2:ℝ)^(2*(2*2)),
    8*((2:ℕ).factorial:ℝ)*Real.exp (7+4*((2:ℕ):ℝ)^2)*(880000:ℝ)^2,by positivity,by positivity,?_⟩
  refine h.mono fun τ hτ => ?_
  intro N K I O _ _ _ _ _ v l s d h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  have h₁₆ := (hτ (K := K) (I := I) (O := O) v l s a d h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅).1
  clear hτ h
  beta_reduce at h₁₆
  simp only [poolQuot,poolMass,poolNum,proxy,score]
  convert h₁₆ using 1

set_option maxHeartbeats 1600000 in
theorem tilt_form (a R γ : ℝ) (ha : 1 ≤ a) (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {N K : ℕ} {I : Type u₁} {O : Type u₂}
      [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (l s d : ℝ),
      PoolData K I O v l d a τ → l = γ*a*d → |s| ≤ R*√(Real.log (1/τ)) →
      ∃ G : Row N → ℝ,
        (∀ f : Row N → ℝ, tiltedPoolExpect (K := K) (I := I) (O := O) v l (-s*d) f =
          rowAvg (K+Fintype.card I) univ fun U => f U*(G U*
            proxy v (((K+Fintype.card I:ℕ):ℝ)*(N-(K+Fintype.card I:ℕ))/(N*d)) s U)) ∧
        rowAvg (K+Fintype.card I) univ (fun U => |G U-1|^2) ≤ B*((1+|s|)^14*τ)^2 := by
  classical
  obtain ⟨C,D,hC,hD,h₀⟩ := relative_window.{u₁,u₂} a R γ hγ (by linarith)
  refine ⟨D*C^28,by positivity,?_⟩
  filter_upwards [h₀] with τ hτ
  intro N K I O _ _ _ _ v l s d h hl hs
  have hne := h.ordered
  let k := K+Fintype.card I
  have hk₀ : (0:ℝ) < (k:ℝ) := by
    change (0:ℝ) < ((K+Fintype.card I:ℕ):ℝ)
    rw [h.size]; have := h.d_pos; positivity
  have hpart : 5*(k:ℝ) ≤ 3*N := h.part
  have hkN : k < N := by
    have : (k:ℝ) < N := by linarith
    exact_mod_cast this
  have hk₁ : 1 ≤ k := by exact_mod_cast hk₀
  have hlk : l+l ≤ 2/5*(k:ℝ) := by
    change l+l ≤ 2/5*((K+Fintype.card I:ℕ):ℝ)
    rw [h.size,hl]
    have : 0 < a*d := by have := h.d_pos; positivity
    nlinarith
  have hcap : ⌊l+l⌋₊ ≤ N-k := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_sub hkN.le]
    linarith
  have h₁ := hτ (K := K) (I := I) (O := O) v l s d hl ha le_rfl hs (by omega) h.d_pos h.cap
    (by omega) hkN hcap h.size h.zero h.norm h.bound h.part
  refine ⟨poolQuot K I O v l (-s*d) _ s,fun g => pool_tilt_density v _ g fun U =>
    (Real.exp_pos _).ne',?_⟩
  rw [← poolMass_mean (O := O)]
  exact h₁.trans (le_of_eq (by ring))

end WindowRepairs
