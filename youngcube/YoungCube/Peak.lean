module
public import YoungCube.Coords
public import YoungCube.Pairs
public import YoungCube.Axis
public import YoungCube.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real
open scoped ENNReal
namespace YoungCube

def peak (p : ℝ≥0∞) := if p = 1 then 2 else if p ≤ 2 then B p.toReal else 6 / flat p

def factor (p q : ℝ≥0∞) := max 1 (max (peak p / flat q) (peak q / flat p))

theorem swap_scalar {p q : ℝ≥0∞} {K : ℝ} (h : Scalar p q K) : Scalar q p K := by
  intro a b c e ha hb hc he
  rw [show outSq a b c e = outSq c e a b by unfold outSq; ring, mul_comm (pairSq q a b)]
  exact h c e a b hc he ha hb

theorem peak_le {p q : ℝ≥0∞} {K : ℝ} (hp : 1 ≤ p) (h : Scalar p q K) :
    peak p ≤ K * flat q := by
  have test (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) := h a b 1 1 ha hb zero_le_one zero_le_one
  unfold peak
  split
  · have ht := test 1 0 zero_le_one le_rfl
    rw [pair_flat, pair_zero hp zero_le_one] at ht
    norm_num [outSq] at ht
    exact ht
  next hn =>
    split
    next h2 =>
      have h1 := lt_of_le_of_ne hp (Ne.symm hn)
      let t := T p.toReal
      obtain ⟨ha,hb,hc⟩ := coords_exp h1 h2 t
      have ht := test _ _ (exp_pos (t/2)).le (exp_pos (-(t/2))).le
      rw [outSq, ha, hb, pair_flat, mul_assoc 2 (exp _), hc] at ht
      apply (div_le_iff₀ (Dpos _ _)).2
      change 4*cosh t + 2 ≤ K * flat q * D p.toReal t
      linarith
    next =>
      have ht := test 1 1 zero_le_one zero_le_one
      rw [pair_flat, pair_flat, outSq] at ht
      apply (div_le_iff₀ (flat_pos _)).2
      linarith

theorem factor_min {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℝ) (h : Scalar p q k) :
    factor p q ≤ k := by
  have ht := h 1 0 1 0 zero_le_one le_rfl zero_le_one le_rfl
  rw [pair_zero hp zero_le_one, pair_zero hq zero_le_one] at ht
  norm_num [outSq] at ht
  exact max_le ht (max_le ((div_le_iff₀ (flat_pos _)).2 (peak_le hp h))
    ((div_le_iff₀ (flat_pos _)).2 (peak_le hq (swap_scalar h))))

theorem axis_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    outSq a b 1 1 ≤ peak p * pairSq p a b := by
  unfold peak outSq
  split
  · subst p; rw [pair_one]; nlinarith
  next hn =>
    split
    next h2 =>
      have h1 := lt_of_le_of_ne hp (Ne.symm hn)
      obtain ⟨-, hs, hs2⟩ := small_real h1 h2
      have pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
          outSq x y 1 1 ≤ B p.toReal * pairSq p x y := by
        obtain ⟨t, ht, hsum, hnrm⟩ := coords h1 h2 hx hy
        rw [outSq, hsum, hnrm]
        linear_combination x*y * axis_le hs hs2 ht
      have hpos : 0 < p.toReal := by linarith
      have cont : Continuous (fun z : ℝ => B p.toReal * pairSq p (a+z) (b+z)) := by
        simp only [pairSq, ite_eq_right (small_real h1 h2).1]
        have hc (x : ℝ) : Continuous (fun z : ℝ => (x+z)^p.toReal) :=
          (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hpos.le)
        exact continuous_const.mul (((hc a).add (hc b)).rpow_const
          (fun _ => Or.inr (by positivity)))
      have cl := isClosed_le (f := fun z : ℝ => outSq (a+z) (b+z) 1 1)
        (by unfold outSq; fun_prop) cont
      have hsub := closure_minimal (s := Set.Ioi (0:ℝ))
        (fun z hz => pos (a+z) (b+z) (add_pos_of_nonneg_of_pos ha hz)
          (add_pos_of_nonneg_of_pos hb hz)) cl
      rw [closure_Ioi] at hsub
      simpa [outSq] using hsub (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)
    next h2 =>
      have h := pair_large (le_of_not_ge h2) ha hb
      rw [div_mul_eq_mul_div, le_div_iff₀ (flat_pos p)]
      nlinarith only [h, mul_nonneg (flat_pos p).le (sq_nonneg (a-b))]

end YoungCube
