module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Joined.Window.RankTail

@[expose] public section

open Finset
open scoped BigOperators

namespace Window


theorem positive_rank_step {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (h0 : (b.rank 0).Nonempty)
    (hk : 0 < (b.K : ℝ)) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) (j : ℕ) :
    b.W (j+1 : ℕ) ≤ b.W j * (Real.exp b.ell * ((b.K : ℝ) / (b.K + j + 1))) := by
  let u := (b.m : ℝ) - b.K
  let v := (b.N : ℝ) - b.g
  let k := (b.K : ℝ)
  let g := (b.g : ℝ)
  let B := u * g / (k * v)
  have hB : 0 < B := div_pos (mul_pos hU hg) (mul_pos hk hv)
  have hExp : Real.exp b.ell = B := by
    have he : b.ell = Real.log B := by
      unfold Split.ell Split.a Split.e B u v k g
      congr 1
      have hm' : (0 : ℝ) < b.m := by linarith
      have hN' : (0 : ℝ) < b.N := by linarith
      field_simp
    rw [he, Real.exp_log hB]
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hkj : 0 < k + j + 1 := by positivity
  by_cases hJ : (b.rank (j+1 : ℕ)).Nonempty
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := rank_bounds hm hK hJ
    obtain ⟨h₁₀, h₂₀, h₃₀, h₄₀⟩ := rank_bounds hm hK h0
    have hJ' : (b.rank (j : ℤ)).Nonempty := by
      apply rank_nonempty_of_bounds hm hK <;> omega
    have hjU : (j : ℝ) ≤ u := by
      have hh : (b.K : ℝ) + ((j+1 : ℕ) : ℝ) ≤ b.m := by exact_mod_cast h₂
      dsimp [u]
      push_cast at hh
      linarith
    have hjG : (j : ℝ) ≤ g := by
      have hh : 0 ≤ (b.g : ℝ) - ((j+1 : ℕ) : ℝ) := by exact_mod_cast h₃
      dsimp [g]
      push_cast at hh
      linarith
    have hRp : (0 : ℝ) < b.W j := rank_weight_pos hJ'
    have hEq := rank_ratio b (j : ℤ) hm hK hJ'
    push_cast
    rw [hExp]
    rw [mul_comm (b.W j)]
    apply (div_le_iff₀ hRp).mp
    rw [hEq]
    have he : rankRatio b (j : ℤ) =
        (u - j) * (g - j) / ((k + j + 1) * (v + j + 1)) := by
      unfold rankRatio u g k v
      push_cast
      rfl
    rw [he]
    have hFact : B * (k / (k + j + 1)) = u * g / ((k + j + 1) * v) := by
      unfold B
      have hk' : k ≠ 0 := hk.ne'
      have hv' : v ≠ 0 := hv.ne'
      field_simp [hk', hv']
    rw [hFact]
    exact div_le_div₀ (mul_nonneg hU.le hg.le)
      (mul_le_mul (by linarith) (by linarith) (by linarith) hU.le)
      (mul_pos hkj hv) (mul_le_mul_of_nonneg_left (by linarith) hkj.le)
  · have he := not_nonempty_iff_eq_empty.mp hJ
    have hz : b.W (j+1 : ℕ) = 0 := by unfold Split.W; rw [he]; simp
    rw [hz]
    have hw : 0 ≤ b.W j := by unfold Split.W; positivity
    exact mul_nonneg hw (mul_nonneg (Real.exp_pos _).le (div_nonneg hk.le hkj.le))


/-- The one-step ratio bound summed over the whole positive range.
Empty ranks are included and never require taking a logarithm of zero. -/
theorem rank_positive_log_sum {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (hk : 0 < (b.K : ℝ)) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) (j : ℕ) :
    b.W (j : ℕ) ≤ b.W 0 * Real.exp (b.ell * j -
      ∑ i ∈ range j, Real.log (1 + ((i : ℝ) + 1) / b.K)) := by
  have h0 : (b.rank 0).Nonempty := by
    have hUK : (b.K : ℝ) ≤ b.m := by linarith
    have hvG : (b.g : ℝ) ≤ b.N := by linarith
    have hUK' : (b.K : ℤ) ≤ b.m := by exact_mod_cast hUK
    have hvG' : (b.g : ℤ) ≤ b.N := by exact_mod_cast hvG
    exact rank_nonempty_of_bounds hm hK (by omega) (by omega) (by omega) (by omega)
  induction j with
  | zero => simp
  | succ j ih =>
    let u : ℝ := 1 + ((j : ℝ) + 1) / b.K
    have hu : 0 < u := by unfold u; positivity
    have he : (b.K : ℝ) / (b.K + j + 1) = 1 / u := by
      unfold u
      field_simp [hk.ne']
      ring
    refine (positive_rank_step b hm hK h0 hk hU hg hv j).trans ?_
    rw [he, ← Real.exp_log hu]
    calc
      _ ≤ (b.W 0 * Real.exp (b.ell * j -
            ∑ i ∈ range j, Real.log (1 + ((i : ℝ) + 1) / b.K))) *
          (Real.exp b.ell * (1 / Real.exp (Real.log u))) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by
        rw [← div_eq_mul_one_div, ← Real.exp_sub, mul_assoc, ← Real.exp_add, sum_range_succ, Nat.cast_succ]
        congr 2
        unfold u
        ring

/-- A lower bound on the logarithms from the last half of the steps.
The constant is valid for all positive j, including j much larger
than the central count. -/
theorem rank_positive_log_cost (k : ℝ) (hk : 0 < k) (j : ℕ) :
    (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / k) ≤
      ∑ i ∈ range j, Real.log (1 + ((i : ℝ) + 1) / k) := by
  let h := j / 2
  let f (i : ℕ) := Real.log (1 + ((i : ℝ) + 1) / k)
  let t : ℝ := (j : ℝ) / (2 * k)
  have ht : 0 ≤ t := by unfold t; positivity
  have h₀ : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hhalf : (j : ℝ) / 2 ≤ (j - h : ℕ) := by
    have hh : j ≤ 2 * (j - h) := by unfold h; omega
    have h' : (j : ℝ) ≤ 2 * ((j - h : ℕ) : ℝ) := by exact_mod_cast hh
    linarith only [h']
  have hlog : Real.log (1 + (j : ℝ) / k) ≤ 2 * Real.log (1 + t) := by
    rw [show (2 : ℝ) * Real.log (1 + t) = Real.log ((1 + t)^2) by simp [Real.log_pow]]
    have ht' : (j : ℝ) / k = 2 * t := by unfold t; ring
    exact Real.log_le_log (by positivity) (by rw [ht']; nlinarith only [sq_nonneg t])
  have hm : Ico h j ⊆ range j := by
    intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2
  calc
    _ ≤ ((j : ℝ) / 4) * (2 * Real.log (1 + t)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ((j : ℝ) / 2) * Real.log (1 + t) := by ring
    _ ≤ ((j - h : ℕ) : ℝ) * Real.log (1 + t) :=
      mul_le_mul_of_nonneg_right hhalf h₀
    _ = ∑ _i ∈ Ico h j, Real.log (1 + t) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    _ ≤ ∑ i ∈ Ico h j, f i := by
      apply sum_le_sum
      intro i hi
      have hhi := (mem_Ico.mp hi).1
      have hnat : j ≤ 2 * (i + 1) := by unfold h at hhi; omega
      have hreal : (j : ℝ) ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast hnat
      apply Real.log_le_log (by linarith)
      unfold t
      have hl : (j : ℝ) / 2 ≤ (i : ℝ) + 1 := by linarith only [hreal]
      rw [show (j : ℝ) / (2 * k) = ((j : ℝ) / 2) / k by ring]
      linarith only [div_le_div_of_nonneg_right hl hk.le]
    _ ≤ ∑ i ∈ range j, f i :=
      sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => Real.log_nonneg (by linarith [show 0 ≤ (((i : ℝ) + 1) / k) by positivity]))

theorem rank_positive_log_envelope {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (hk : 0 < (b.K : ℝ)) (hU : 0 < (b.m : ℝ) - b.K)
    (hg : 0 < (b.g : ℝ)) (hv : 0 < (b.N : ℝ) - b.g) (j : ℕ) :
    b.W (j : ℕ) ≤ b.W 0 * Real.exp
      (b.ell * j - (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / b.K)) := by
  refine (rank_positive_log_sum b hm hK hk hU hg hv j).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (rank_positive_log_cost b.K hk j) _)) (by unfold Split.W; positivity)


/-- The lower side of the rank comparison, derived from the finite
§21.1 expansion. Here d is any common lower bound for the four
central part counts. -/
theorem rank_negative_log_envelope {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) (d : ℝ) (l : ℕ) (hd : 0 < d)
    (hU : d ≤ (b.m : ℝ) - b.K) (hk : d ≤ (b.K : ℝ))
    (hg : d ≤ (b.g : ℝ)) (hv : d ≤ (b.N : ℝ) - b.g)
    (hl : (l : ℝ) + 1 ≤ d / 2) :
    b.W 0 ≤ b.W (-(l : ℤ)) * Real.exp (b.ell * l + 8 * ((l : ℝ) + (l : ℝ)^2) / d) := by
  let A := 1 / ((b.m : ℝ) - b.K) + 1 / (b.g : ℝ) + 1 / (b.K : ℝ) +
    1 / ((b.N : ℝ) - b.g)
  have hA : A ≤ 4 / d := by
    have hb (x : ℝ) (hx : d ≤ x) : 1 / x ≤ 1 / d :=
      one_div_le_one_div_of_le hd hx
    unfold A
    calc
      _ ≤ 1 / d + 1 / d + 1 / d + 1 / d :=
        add_le_add (add_le_add (add_le_add (hb _ hU) (hb _ hg)) (hb _ hk)) (hb _ hv)
      _ = _ := by ring
  have hE := finite_rank_expansion b hm hK d l hd hU hk hg hv hl
    (-(l : ℤ)) (by simp)
  push_cast at hE
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), neg_sq] at hE
  change |Real.log (b.W (-(l : ℤ)) / b.W 0) - b.ell * (-(l : ℝ)) +
    A * (l : ℝ)^2 / 2| ≤ (l : ℝ) * (4 / d + 8 / d^2 * ((l : ℝ) + 1)^2) at hE
  have hElower := (abs_le.mp hE).1
  have hErr :
      (l : ℝ) * (4 / d + 8 / d^2 * ((l : ℝ) + 1)^2) ≤
        (8 * (l : ℝ) + 4 * (l : ℝ)^2) / d := by
    have h₀ := mul_le_mul_of_nonneg_left hl
      (show (0 : ℝ) ≤ 8 * (l : ℝ) * ((l : ℝ) + 1) by positivity)
    apply (le_div_iff₀ hd).mpr
    calc
      _ = (l : ℝ) * 4 + (8 * (l : ℝ) * ((l : ℝ) + 1)^2) / d := by
        field_simp [hd.ne']
      _ ≤ _ := by
        have hh : (8 * (l : ℝ) * ((l : ℝ) + 1)^2) / d ≤ 4 * (l : ℝ) * ((l : ℝ) + 1) := by
          apply (div_le_iff₀ hd).mpr
          linarith only [h₀]
        linarith only [hh]
  have hA' : A * (l : ℝ)^2 / 2 ≤ (2 * (l : ℝ)^2) / d := by
    calc
      _ ≤ (4 / d) * (l : ℝ)^2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hErr' : (8 * (l : ℝ) + 6 * (l : ℝ)^2) / d ≤
      8 * ((l : ℝ) + (l : ℝ)^2) / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith only [sq_nonneg (l : ℝ)]
  have hlog : -(b.ell * (l : ℝ) + 8 * ((l : ℝ) + (l : ℝ)^2) / d) ≤
      Real.log (b.W (-(l : ℤ)) / b.W 0) := by
    have hsum := add_le_add hErr hA'
    rw [← add_div, show (8 * (l : ℝ) + 4 * (l : ℝ)^2) + 2 * (l : ℝ)^2 =
      8 * (l : ℝ) + 6 * (l : ℝ)^2 by ring] at hsum
    linarith only [hElower, hsum.trans hErr']
  have hRank (j : ℤ) (hj : |j| ≤ (l : ℤ)) : (b.rank j).Nonempty := by
    have hj' : |(j : ℝ)| ≤ (l : ℝ) := by exact_mod_cast hj
    obtain ⟨hjL, hjR⟩ := abs_le.mp hj'
    apply rank_nonempty_of_bounds hm hK
    · exact_mod_cast (show (0 : ℝ) ≤ b.K + j by linarith)
    · exact_mod_cast (show (b.K : ℝ) + j ≤ b.m by linarith)
    · exact_mod_cast (show (0 : ℝ) ≤ b.g - (j : ℝ) by linarith)
    · exact_mod_cast (show (b.g : ℝ) - j ≤ b.N by linarith)
  have hW₀ := rank_weight_pos (hRank 0 (by simp))
  have hWl := rank_weight_pos (hRank (-(l : ℤ)) (by simp))
  have hE' := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hWl hW₀), Real.exp_neg] at hE'
  have ha := (le_div_iff₀ hW₀).mp hE'
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv, mul_comm] using ha)

end Window
