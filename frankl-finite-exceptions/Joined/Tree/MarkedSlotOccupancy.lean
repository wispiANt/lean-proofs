module

public import Joined.Tree.MarkedPoolGeometry

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Balanced cyclic designations leave enough room in both cells of
each non-root pool. The same bound covers holes, whose occupancy in
the pool is zero. -/
theorem marked_slot_occupancy_room {r rows marks n k i j : ℕ} (I : Finset ℕ)
    (g : ℝ) (hg : 96 ≤ g) (hr : 0 < r) (hI : I.Nonempty) (hrows : r ≤ 3*rows)
    (hmarks : marks ≤ r) (hpool : (I.card : ℝ)*g/2 ≤ k) (hpop : (r : ℝ)*g/2 ≤ n)
    (hrest : n ≤ 3*(n-k)) (hi : i ≤ (receivedSlots 0 marks rows I).card) (hj : j ≤ marks) :
    let η := max ((marks : ℝ)/n) (((receivedSlots 0 marks rows I).card : ℝ)/k)
    η ≤ 8/g ∧ (i : ℝ) ≤ η*k ∧ (j : ℝ) ≤ η*n ∧
      2*i ≤ k ∧ 2*j ≤ n-k ∧ i+1 ≤ k ∧ j+1 ≤ n-k := by
  intro η
  have hg₀ : 0 < g := by linarith
  have hk : 0 < k := by
    have h := mul_pos (by exact_mod_cast card_pos.mpr hI : (0 : ℝ) < I.card) hg₀
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hn : 0 < n := by
    have h := mul_pos (by exact_mod_cast hr : (0 : ℝ) < r) hg₀
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hn' : 0 < n-k := by omega
  have hkn : k ≤ n := by omega
  have hη := marked_slot_density_bound I g hg₀ hr hI hrows hmarks hpool hpop
  have hη' : η ≤ 1/12 := hη.trans ((div_le_iff₀ hg₀).mpr (by linarith))
  have hi' : (i : ℝ) ≤ η*k := by
    have hraw := (div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp
      (le_max_right ((marks : ℝ)/n) (((receivedSlots 0 marks rows I).card : ℝ)/k))
    exact (by exact_mod_cast hi : (i : ℝ) ≤ (receivedSlots 0 marks rows I).card).trans hraw
  have hj' : (j : ℝ) ≤ η*n := by
    have hraw := (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp
      (le_max_left ((marks : ℝ)/n) (((receivedSlots 0 marks rows I).card : ℝ)/k))
    exact (by exact_mod_cast hj : (j : ℝ) ≤ marks).trans hraw
  have hi₂ : 2*i ≤ k := by
    have h := hi'.trans (mul_le_mul_of_nonneg_right hη' (by positivity : (0 : ℝ) ≤ k))
    exact_mod_cast (show (2 : ℝ)*i ≤ k by linarith)
  have hj₂ : 2*j ≤ n-k := by
    have h := hj'.trans (mul_le_mul_of_nonneg_right hη' (by positivity : (0 : ℝ) ≤ n))
    have hrest' : (n : ℝ) ≤ 3*((n : ℝ)-k) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hkn] using
        (show (n : ℝ) ≤ ((3*(n-k) : ℕ) : ℝ) by exact_mod_cast hrest)
    have hn₀ : (0 : ℝ) ≤ n := by positivity
    have hreal : (2 : ℝ)*j ≤ (n : ℝ)-k := by linarith
    rw [← Nat.cast_sub hkn] at hreal
    exact_mod_cast hreal
  exact ⟨hη,hi',hj',hi₂,hj₂,by omega,by omega⟩

end WindowTree
