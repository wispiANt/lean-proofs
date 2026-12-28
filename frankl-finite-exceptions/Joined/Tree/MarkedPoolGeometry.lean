module

public import Joined.Tree.BalancedSlots
public import Joined.Tree.DesignationEvents

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- At the actual non-root pool sizes, the unexposed part supports
the reveal variance bound for either ordered part separately. -/
theorem nonroot_tilt_pool_room (r b g L n k : ℕ)
    (hr : 0 < r) (hg : 0 < g) (hb : 5*b ≤ 3*r)
    (hL : 20*L ≤ g) (hn : 19*(r*g) ≤ 20*n)
    (hk₀ : b*(g-L) ≤ k) (hk₁ : k ≤ b*(g+L)) :
    k ≤ n ∧ n ≤ 3*(n-k) ∧
    (b : ℝ)*(g : ℝ)/2 ≤ k ∧ (k : ℝ)/(n+1-k : ℕ) ≤ 12*b/r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hb' : 5*(b : ℝ) ≤ 3*r := by exact_mod_cast hb
  have hL' : 20*(L : ℝ) ≤ g := by exact_mod_cast hL
  have hn' : 19*((r : ℝ)*g) ≤ 20*n := by exact_mod_cast hn
  have hkg : (k : ℝ) ≤ (b : ℝ)*((g : ℝ)+L) := by exact_mod_cast hk₁
  have hkg' : (b : ℝ)*((g : ℝ)-L) ≤ k := by
    simpa only [Nat.cast_sub (show L ≤ g by omega),Nat.cast_mul] using
      (show ((b*(g-L) : ℕ) : ℝ) ≤ k by exact_mod_cast hk₀)
  have hk : (3 : ℝ)*k ≤ 2*n := by
    have h₁ := mul_le_mul_of_nonneg_right hb' hg'.le
    have h₂ := mul_le_mul_of_nonneg_left hL' (show 0 ≤ (b : ℝ) by positivity)
    nlinarith only [h₁,h₂,hkg,hn']
  have hkn : k ≤ n := by
    exact_mod_cast (show (k : ℝ) ≤ n by linarith only [hk,Nat.cast_nonneg (α := ℝ) k])
  have hrest : n ≤ 3*(n-k) := by
    have h := (show 3*k ≤ 2*n by exact_mod_cast hk)
    omega
  have hpool : (b : ℝ)*(g : ℝ)/2 ≤ k := by
    nlinarith only [hkg',mul_le_mul_of_nonneg_left hL' (show 0 ≤ (b : ℝ) by positivity)]
  have hn₂ : (r : ℝ)*(g : ℝ)/2 ≤ n := by
    nlinarith only [hn',mul_nonneg hr'.le hg'.le]
  have hk₂ : (k : ℝ) ≤ 2*b*(g : ℝ) := by
    nlinarith only [hkg,mul_le_mul_of_nonneg_left hL' (show 0 ≤ (b : ℝ) by positivity),
      mul_nonneg (show 0 ≤ (b : ℝ) by positivity) hg'.le]
  exact ⟨hkn,hrest,hpool,pool_exposure_scale n k b r g hr hn₂ hk₂ hrest hkn⟩

/-- The marked likelihood budget for weights 1+σg·a depends on the
actual part scale g and has no upper bound on the ratio of part sizes. -/
theorem marked_pool_likelihood_scale {r rows marks n k : ℕ} (I : Finset ℕ)
    (g σ : ℝ) (hg : 0 < g) (hσ : 0 ≤ σ) (hr : 0 < r) (hI : I.Nonempty)
    (hrows : r ≤ 3*rows) (hmarks : marks ≤ r)
    (hpool : (I.card : ℝ)*g/2 ≤ k) (hpop : (r : ℝ)*g/2 ≤ n)
    (a : Fin n → ℝ) :
    let η := max ((marks : ℝ)/n) (((receivedSlots 0 marks rows I).card : ℝ)/k)
    let w (x : Fin n) := 1+σ*g*a x
    η^2*(∑ x, (w x-1)^2)/(r : ℝ) ≤ 64*σ^2*(∑ x, (a x)^2)/(r : ℝ) := by
  intro η w
  have hη := marked_slot_density_bound I g hg hr hI hrows hmarks hpool hpop
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ (marks : ℝ)/n).trans (le_max_left _ _)
  have h (x : Fin n) : (w x-1)^2 = (σ*g)^2*(a x)^2 := by dsimp only [w]; ring
  simp_rw [h,← mul_sum]
  have hη₂ : η^2 ≤ (8/g)^2 := pow_le_pow_left₀ hη₀ hη 2
  calc
    _ ≤ (8/g)^2*((σ*g)^2*(∑ x, (a x)^2))/(r : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη₂ (by positivity)) (by positivity)
    _ = _ := by field_simp [hg.ne']; ring

end WindowTree
