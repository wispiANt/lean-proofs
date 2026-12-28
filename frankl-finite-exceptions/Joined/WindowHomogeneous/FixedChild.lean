module

public import Joined.WindowHomogeneous.PoolSwap
public import Joined.WindowHomogeneous.TopPair

@[expose] public section

/-! The state of the induction at a constant number of rows. At each index a finite coin over
tests of the pool. Everything is expressed by the pool law, so that no probability space is
carried from one size to the next. -/

open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
open WindowMerge
noncomputable section

/-- A finite coin over tests of `n` rows with certificate `P`. -/
structure CoinTest (N : ℕ) (v : Fin N → ℝ) (P : Finset (Fin N) → Prop) where
  C : Type
  fC : Fintype C
  α : C → ℝ
  nonneg : ∀ q, 0 ≤ α q
  sum : ∑ q, α q = 1
  F : C → Finset (Fin N) → Prop
  shift : ∀ q, RightShift v (F q)
  cert : ∀ q S, F q S → P S

attribute [instance] CoinTest.fC

variable {N : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop}

/-- The probability of passing at time `z`. -/
def CoinTest.pass (c : CoinTest N v P) (d n : ℕ) (z : ℝ) : ℝ :=
  ∑ q, c.α q*poolProb d n v z (c.F q)

/-- The probability that the test and the sign of the score differ. -/
def CoinTest.miss (c : CoinTest N v P) (d n : ℕ) (z : ℝ) : ℝ :=
  ∑ q, c.α q*poolProb d n v z (fun S => ¬(c.F q S ↔ 0 ≤ ∑ i ∈ S, v i))

/-- The mean cutoff on the clip `[-x,x]`. -/
def CoinTest.mean (c : CoinTest N v P) (d n : ℕ) (x : ℝ) : ℝ :=
  -x+∫ z in (-x)..x, c.pass d n z

/-- `P(|T| ≥ z)` for the cutoff of the test, up to a null set of `z`. -/
def CoinTest.wide (c : CoinTest N v P) (d n : ℕ) (z : ℝ) : ℝ :=
  c.pass d n z+(1-c.pass d n (-z))

/-- The state after a constant number `n` of rows: the test reads the sign of the score in the
limit, and the cutoffs have bounded `h`-th moments. -/
structure FixedState (N d : ℕ → ℕ) (v : ∀ i, Fin (N i) → ℝ) (H : ℕ → ℝ) (n : ℕ) (h : ℝ)
    (P : ∀ i, Finset (Fin (N i)) → Prop) (c : ∀ i, CoinTest (N i) (v i) (P i)) : Prop where
  miss : ∀ z, Tendsto (fun i => (c i).miss (d i) n z) atTop (𝓝 0)
  moment : ∃ M : ℝ, ∀ᶠ i in atTop,
    ∫ z in (0:ℝ)..(n*H i), h*z^(h-1)*(c i).wide (d i) n z ≤ M

variable {d n : ℕ} {τ H z : ℝ}

theorem CoinTest.pass_nonneg (c : CoinTest N v P) (w : ScoreWin N d v τ H) (hn : 0 < n)
    (hz : |z| ≤ n*H) : 0 ≤ c.pass d n z :=
  Finset.sum_nonneg fun q _ => mul_nonneg (c.nonneg q) (poolProb_nonneg w hn hz _)

theorem CoinTest.pass_le_one (c : CoinTest N v P) (w : ScoreWin N d v τ H) (hn : 0 < n)
    (hsz : 5*(n*d) ≤ 3*N) (hz : |z| ≤ n*H) : c.pass d n z ≤ 1 :=
  (Finset.sum_le_sum fun q _ =>
    mul_le_of_le_one_right (c.nonneg q) (poolProb_le_one w hn hsz hz _)).trans c.sum.le

theorem CoinTest.pass_continuous (c : CoinTest N v P) (d n : ℕ) : Continuous (c.pass d n) := by
  unfold CoinTest.pass
  exact continuous_finsetSum _ fun q _ => continuous_const.mul (poolProb_continuous ..)

theorem CoinTest.wide_continuous (c : CoinTest N v P) (d n : ℕ) : Continuous (c.wide d n) := by
  unfold CoinTest.wide
  exact (c.pass_continuous d n).add
    (continuous_const.sub ((c.pass_continuous d n).comp continuous_neg))

theorem CoinTest.wide_nonneg (c : CoinTest N v P) (w : ScoreWin N d v τ H) (hn : 0 < n)
    (hsz : 5*(n*d) ≤ 3*N) (hz : |z| ≤ n*H) : 0 ≤ c.wide d n z :=
  add_nonneg (c.pass_nonneg w hn hz)
    (sub_nonneg.mpr (c.pass_le_one w hn hsz (by rwa [abs_neg])))

theorem poolProb_mono (w : ScoreWin N d v τ H) (hn : 0 < n) (hz : |z| ≤ n*H)
    {E F : Finset (Fin N) → Prop} (h : ∀ S, E S → F S) :
    poolProb d n v z E ≤ poolProb d n v z F := by
  classical
  have hl : 0 < nodeRate d n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  unfold poolProb
  rw [← sub_nonneg,← pool_sub]
  refine pool_nonneg hl (win_clip w hn hz) fun U => ?_
  by_cases h₁ : E U
  · simp [h₁,h U h₁]
  · by_cases h₂ : F U <;> simp [h₁,h₂]

theorem CoinTest.pass_le_cert (c : CoinTest N v P) (w : ScoreWin N d v τ H) (hn : 0 < n)
    (hz : |z| ≤ n*H) : c.pass d n z ≤ poolProb d n v z P := by
  refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (poolProb_mono w hn hz (c.cert q)) (c.nonneg q)).trans ?_
  rw [← Finset.sum_mul,c.sum,one_mul]

end
end WindowHomogeneous
