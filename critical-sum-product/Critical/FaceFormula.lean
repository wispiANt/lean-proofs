module
public import Critical.WinningLevel
public import Critical.PairLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.Cert

def depth (x ε : ℝ) := ⌈2*length x ε⌉₊

def Resolved (p : Fin r → ℝ) (i j : Fin r) (d : ℕ) :=
  ∀ P, Admissible p 1 P → root P = M p 1 →
    ∃ s ≤ d, 1 ≤ s ∧ ∃ D : Family s, Winner p i j D ∧ P s = indicator (One.paired i j D)

theorem resolve (hr : 3 ≤ r) (ha : 0 < α) (a : α ≤ 1/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Resolved p i j (depth (1-p i) ε) := by
  have G := gapFactor_pos r ha
  have C : 0 < savingFactor r α := by unfold savingFactor; positivity
  have L : 0 < -log α := neg_pos.mpr (log_neg ha (by linarith))
  let t := min 1 ((1/16384)/(savingFactor r α*(2*gapFactor r α)))
  have w : 0 < t := lt_min zero_lt_one (by positivity)
  have q : t ≤ 1 := min_le_left _ _
  have g : savingFactor r α*t*(2*gapFactor r α) ≤ 1/16384 := by
    rw [mul_comm (savingFactor r α),mul_assoc,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let η := min (t^2/8) (min (1/4096) (1/(8*(-log α))))
  have v : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have y : η ≤ t^2/8 := min_le_left _ _
  have u : η ≤ 1/4096 := (min_le_right _ _).trans (min_le_left _ _)
  have z : 8*η*(-log α) ≤ 1 := by
    rw [mul_comm 8,mul_assoc,← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [small_eventually ha,profile_estimates hr ha a v,zero_loss r ha v w q y g z u,
    winner_length ha a zero_lt_one] with ε s est zer len
  intro p i j hp ne e hx P b m
  obtain ⟨k,h⟩ := est hp ne e hx b m
  obtain ⟨f,d⟩ := zer hp ne e hx b m h
  obtain ⟨n,_,l,D,W,E⟩ := level_winner hp ne b m
    (level_eq hp ne b m s h hx.2 v.le (by linarith) f d)
  refine ⟨n,?_,l,D,W,E⟩
  have R := len r p hp i j ne hx e n D W
  rw [one_add_one_eq_two] at R
  exact_mod_cast R.trans (Nat.le_ceil _)

variable {d : ℕ}

theorem Resolved.phase (h : Resolved p i j d) (hp : Parameters p) : Phase p 1 d := by
  intro P b m
  obtain ⟨s,u,_,D,_,g⟩ := h P b m
  apply binary_mono hp b u
  intro a A
  rw [g,indicator]
  split <;> simp

def dualValue (p : Fin r → ℝ) (i j : Fin r) (D : Family k) :=
  μ (1-p i) D*(1-μ (p j) D)*(∏ a ∈ One.rest i j, p a)^k

theorem Resolved.formula (h : Resolved p i j d) (hp : Parameters p) (ne : i ≠ j) :
    IsGreatest {x : ℝ | ∃ s ≤ d, 1 ≤ s ∧ ∃ D : Family s, Downward D ∧ x = dualValue p i j D}
      (M p 1) := by
  obtain ⟨P,b,m,_⟩ := compact_max hp 1
  obtain ⟨s,u,l,D,W,_⟩ := h P b m
  refine ⟨⟨s,u,l,D,W.1,W.2.symm.trans (One.paired_value ne p D)⟩,?_⟩
  rintro x ⟨n,_,_,E,e,rfl⟩
  exact (One.paired_value ne p E).ge.trans
    ((score_le_Mn hp (One.paired_cross ne e)).trans (Mn_le_M hp 1 n))
end Critical.TwoRow
