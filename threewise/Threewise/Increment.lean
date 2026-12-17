module
public import Threewise.IncrementTransfer
public import PaperLib.Combinatorics.Additive.AlmostPeriodicity
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators Classical
open Increment

private lemma codim_bound {C : ℝ} (hC : 1 ≤ C) {p : ℕ} (hp : 100 ≤ p) :
    (⌈C * (((p * (8192*p) : ℕ) : ℝ) + 1)^4⌉₊ : ℝ) ≤
      (C * 8193^4 + 1) * (p:ℝ)^8 := by
  have hc : 0 ≤ C := by linarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  apply le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ C *
    (((p * (8192*p) : ℕ) : ℝ) + 1)^4)).le
  have h : (((p * (8192*p) : ℕ) : ℝ) + 1) ≤ 8193 * (p:ℝ)^2 := by
    push_cast
    nlinarith
  calc
    _ ≤ C * (8193 * (p:ℝ)^2)^4 + (p:ℝ)^8 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hc)
        (one_le_pow₀ hp')
    _ = _ := by ring

/-- Failure of the centered moment bound gives a density increment on a coset. -/
theorem increment :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n p : ℕ} (X : Family n), 100 ≤ p → Even p →
      (1/2:ℝ)^p ≤ dens X → Flat p X ∨
      ∃ (V : Submodule (ZMod 2) (Cube n)) (x : Cube n),
        (Module.finrank (ZMod 2) (Cube n ⧸ V) : ℝ) ≤ K*p^8 ∧
        (1+1/65536:ℝ)*dens X ≤ 𝔼 v : V, ind X (x + v.val) := by
  obtain ⟨C,hC,hap⟩ := AddChar.finiteFieldAlmostPeriodicity_pillar.{0,0}
    (ε := 1/524288) (by norm_num) (by norm_num)
  refine ⟨C * 8193^4 + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro n p X hp _ ha
  by_cases hf : Flat p X
  · exact Or.inl hf
  right
  have ha' : 0 < dens X := lt_of_lt_of_le (by positivity) ha
  obtain ⟨S,hs,hl⟩ := score_lower X hp ha' hf
  obtain ⟨M,hm,hpair⟩ := select X S ha' hl
  have hm' : 0 < dens M := lt_of_lt_of_le (by positivity) hm
  have hd : (2:ℝ) ^ (-((p * (8192*p) : ℕ) : ℝ)) ≤ (M.card : ℝ) / Fintype.card (Cube n) := by
    rw [← dens_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
      ← one_div, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) ha _).trans hm
  obtain ⟨V,hV,hclose⟩ := hap (F := ZMod 2) (by positivity) M M S hd hd
  simp only [AddChar.expectInner_def, mu_eq, ind_eq, conv_eq] at hclose
  obtain ⟨x,hx⟩ := transfer X M S V ha' hm' hs (by
    linarith only [(abs_le.mp hclose).1, hpair])
  exact ⟨V,x, (Nat.cast_le.mpr hV).trans (codim_bound hC hp), hx⟩

end Threewise
