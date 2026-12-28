module

public import Mathlib.Data.Fin.Rev
public import Joined.Tree.GreedyCutoffs
public import Joined.Tree.RootCutoffs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Reading from the other end is reading a prefix of the reversed order. -/
theorem orderSuffix_eq_reversed_prefix {m n : ℕ} (σ : Fin m ↪ Fin n) (k : ℕ) :
    orderSuffix σ k = orderPrefix (Fin.revPerm.toEmbedding.trans σ) k := by
  rw [orderSuffix,orderPrefix,← map_map]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_map]
  constructor
  · intro h
    refine ⟨i.rev,?_⟩
    have hv : (i.rev : ℕ) = m-1-i.val := by rw [Fin.val_rev]; omega
    exact ⟨by omega, by simp [Fin.revPerm]⟩
  · rintro ⟨j,hj,hji⟩
    have he : j.rev = i := hji
    have hv : (j.rev : ℕ) = m-1-j.val := by rw [Fin.val_rev]; omega
    rw [← he]
    omega

/-- Reversing both independent uniform orders preserves the mean of
every cutoff function, including functions with cap parameters fixed. -/
theorem reverse_permutation_expect {m N : ℕ}
    (F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      F (π.1*Fin.revPerm, π.2*Fin.revPerm)) = 𝔼 π, F π := by
  let e := Equiv.prodCongr (Equiv.mulRight (Fin.revPerm (n := m)))
    (Equiv.mulRight (Fin.revPerm (n := N)))
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

/-- The two actual capped root cutoffs, read in opposite directions,
have signed sum strictly below the exchange threshold. -/
theorem completed_root_capped_cutoffs {a : Parameters} {D : Family a.n} (hD : Admissible a D)
    {m N K g z₀ r₁ r₂ L M J q : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ.map σ) ∪ (univ.map τ) = univ)
    (hwidth : m = a.t + a.r*K) (hg : N+z₀ ≤ a.r*g)
    (hz₀ : 2 ≤ z₀) (hzt : z₀ ≤ a.t) (hr : r₁+r₂ = a.r) (hq : 0 < q)
    (hbudget : J*a.r/q+1 ≤ z₀)
    (hr₁ : r₁ ≤ 4*r₂) (hr₂ : r₂ ≤ 4*r₁) (hML : 4*L ≤ M)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(r₁ : ℤ)*M ≤ cap₁) (hcap₂ : -(r₂ : ℤ)*M ≤ cap₂) :
    let lo₁ := -(r₁ : ℤ)*M
    let lo₂ := -(r₂ : ℤ)*M
    let hi₁ := (r₁ : ℤ)*L
    let hi₂ := (r₂ : ℤ)*L
    let test₁ z := upperRankRepair D (univ.map σ) r₁ a.d (K+L) (J*r₁/q)
      (orderPrefix σ ((r₁ : ℤ)*K+z).toNat ∪ orderPrefix τ ((r₁ : ℤ)*g-z).toNat)
    let test₂ z := upperRankRepair D (univ.map σ) r₂ a.d (K+L) (J*r₂/q)
      (orderSuffix σ ((r₂ : ℤ)*K+z).toNat ∪ orderSuffix τ ((r₂ : ℤ)*g-z).toNat)
    (∀ z ∈ Ioc lo₁ hi₁, 0 ≤ (r₁ : ℤ)*K+z ∧ 0 ≤ (r₁ : ℤ)*g-z) →
    (∀ z ∈ Ioc lo₂ hi₂, 0 ≤ (r₂ : ℤ)*K+z ∧ 0 ≤ (r₂ : ℤ)*g-z) →
    (∀ s t, lo₁ < s → s ≤ t → t ≤ hi₁ → test₁ t → test₁ s) →
    (∀ s t, lo₂ < s → s ≤ t → t ≤ hi₂ → test₂ t → test₂ s) →
    min (lastPassing lo₁ hi₁ test₁) cap₁ + min (lastPassing lo₂ hi₂ test₂) cap₂ < z₀ := by
  intro lo₁ lo₂ hi₁ hi₂ test₁ test₂ hs₁ hs₂ hn₁ hn₂
  let x := min (lastPassing lo₁ hi₁ test₁) cap₁
  let y := min (lastPassing lo₂ hi₂ test₂) cap₂
  have hh₁ : lo₁ ≤ hi₁ := le_trans (show lo₁ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ hi₁ from mul_nonneg (by positivity) (by positivity))
  have hh₂ : lo₂ ≤ hi₂ := le_trans (show lo₂ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ hi₂ from mul_nonneg (by positivity) (by positivity))
  have hxLo : lo₁ ≤ x := le_min (lastPassing_bounds hh₁ test₁).1 hcap₁
  have hyLo : lo₂ ≤ y := le_min (lastPassing_bounds hh₂ test₂).1 hcap₂
  have hxHi : x ≤ hi₁ := (min_le_left ..).trans (lastPassing_bounds hh₁ test₁).2
  have hyHi : y ≤ hi₂ := (min_le_left ..).trans (lastPassing_bounds hh₂ test₂).2
  have hML' : (4 : ℤ)*L ≤ M := by exact_mod_cast hML
  have hr₁' : (r₁ : ℤ) ≤ 4*r₂ := by exact_mod_cast hr₁
  have hr₂' : (r₂ : ℤ) ≤ 4*r₁ := by exact_mod_cast hr₂
  have hL : (0 : ℤ) ≤ L := by positivity
  have hZ : J*r₁/q+J*r₂/q < z₀ := (root_budget hq).trans_le (hr.symm ▸ hbudget)
  change x+y < (z₀ : ℤ)
  refine completed_root_cutoffs hD (K := K) (g := g) (upper := K+L) σ τ hparts hwidth hg (by omega) hzt hr hZ
    lo₁ lo₂ x y hxLo hyLo ?_ ?_ ?_ ?_ ?_
  · have hl₁ : lo₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have hl₂ : lo₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    omega
  · intro h
    rw [h]
    dsimp [lo₁,hi₂] at *
    exact (add_le_add le_rfl hyHi).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hr₂' hL,
        mul_le_mul_of_nonneg_left hML' (show (0 : ℤ) ≤ r₁ by positivity)])
  · intro h
    rw [h]
    dsimp [lo₂,hi₁] at *
    exact (add_le_add hxHi le_rfl).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hr₁' hL,
        mul_le_mul_of_nonneg_left hML' (show (0 : ℤ) ≤ r₂ by positivity)])
  · intro s hlo hs
    have hi := mem_Ioc.mpr ⟨hlo,hs.trans hxHi⟩
    exact ⟨(hs₁ s hi).1,(hs₁ s hi).2,
      (lastPassing_survival test₁ hi hn₁).mp (hs.trans (min_le_left ..))⟩
  · intro t hlo ht
    have hi := mem_Ioc.mpr ⟨hlo,ht.trans hyHi⟩
    exact ⟨(hs₂ t hi).1,(hs₂ t hi).2,
      (lastPassing_survival test₂ hi hn₂).mp (ht.trans (min_le_left ..))⟩

/-- A pointwise budget for the two opposite reads bounds the sum of
the two ordinary cutoff means. The same argument can be averaged
over the private cap choices. -/
theorem opposite_root_mean {m N : ℕ}
    (F G : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℤ) (b : ℤ)
    (h : ∀ π, F π + G (π.1*Fin.revPerm,π.2*Fin.revPerm) < b) :
    (𝔼 π, (F π : ℝ))+(𝔼 π, (G π : ℝ)) ≤ (b : ℝ)-1 := by
  rw [← reverse_permutation_expect (fun π => (G π : ℝ)), ← expect_add_distrib]
  refine (expect_le_expect fun π _ => ?_).trans_eq (Fintype.expect_const _)
  have h' : F π + G (π.1*Fin.revPerm,π.2*Fin.revPerm) ≤ b-1 := by have := h π; omega
  exact_mod_cast h'

end WindowTree
