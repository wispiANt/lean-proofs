module

public import FixedProof.Locate.Count
public import FixedProof.Locate.Regime
public import FixedProof.Locate.Lemma55

@[expose] public section

/-!
# Theorem 56: auxiliary facts
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n d : ℕ}

/-- the `d`-sets of a family -/
def sz (d : ℕ) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := G.filter fun X => X.card = d

lemma sz_sized (G : Finset (Finset (Fin n))) : Last.Sized d (sz d G) := fun _ h => (mem_filter.1 h).2

lemma sz_shifted {G : Finset (Finset (Fin n))} (h : Last.Shifted G) : Last.Shifted (sz d G) := by
  intro X hX x y hxy hx hy
  obtain ⟨hX, hc⟩ := mem_filter.1 hX
  refine mem_filter.2 ⟨h X hX x y hxy hx hy, ?_⟩
  rw [card_insert_of_notMem (fun h' => hy (mem_of_mem_erase h')), card_erase_of_mem hx, hc]
  have : 0 < d := hc ▸ card_pos.2 ⟨x, hx⟩
  omega

lemma sz_feasible {r s : ℕ} {G : Finset (Finset (Fin n))} (h : Last.Feasible r s G) : Last.Feasible r s (sz d G) :=
  fun X hX => h X fun i => (mem_filter.1 (hX i)).1

lemma E_sz (G : Finset (Finset (Fin n))) : E d (Last.ind (sz d G)) = E d (Last.ind G) := by
  refine E_congr fun X hX => ?_
  unfold Last.ind sz; simp [mem_filter, hX]

lemma nb_sized {F : Finset (Finset (Fin n))} (h : Last.Sized d F) : Last.Sized d (nb F) := by
  intro X hX
  rcases mem_nb.1 hX with h1 | ⟨Y, hY, a, ha, b, hb, rfl⟩
  · exact h X h1
  · rw [card_insert_of_notMem (fun h' => hb (mem_of_mem_erase h')), card_erase_of_mem ha, h Y hY]
    have : 0 < d := h Y hY ▸ card_pos.2 ⟨a, ha⟩
    omega

/-- the coefficient of Lemma 55 is at least that of the block density -/
lemma coef_ge {r : ℕ} (hr : 0 < r) (h0 : 0 < d) (h : d < n) :
    phi 0 / (r * √((d : ℝ) / n * (1 - d / n))) ≤ kap n d * ((n : ℝ) ^ 2 / (r * d * (n - d))) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (h0.trans h)
  have d0 : (0 : ℝ) < d := by exact_mod_cast h0
  have dn : (d : ℝ) < n := by exact_mod_cast h
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have nd : (0 : ℝ) < n - d := by linarith
  have ph := phi_zero_bounds.1
  have e1 : (d : ℝ) / n * (1 - d / n) = d * (n - d) / n ^ 2 := by field_simp
  rw [e1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq n0.le]
  unfold kap vf
  have n1 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have v1 : √((d : ℝ) * (n - d)) / n ≤ √((d : ℝ) * (n - d) / (n * (n - 1))) := by
    rw [← Real.sqrt_sq n0.le, ← Real.sqrt_div' _ (by positivity)]
    · apply Real.sqrt_le_sqrt
      rw [Real.sqrt_sq n0.le]
      exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
  set s := √((d : ℝ) * (n - d)) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have s2 : s ^ 2 = d * (n - d) := Real.sq_sqrt (by positivity)
  have lhs : phi 0 / (r * (s / n)) = phi 0 * (s / n) * (n ^ 2 / (r * d * (n - d))) := by
    field_simp; rw [show s ^ 2 = d * (n - d) from s2]
  rw [lhs, mul_comm (√_) (phi 0)]
  have : phi 0 * (s / n) ≤ phi 0 * √((d : ℝ) * (n - d) / (n * (n - 1))) := mul_le_mul_of_nonneg_left v1 ph.le
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Locate
