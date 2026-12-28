module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.OneMarkGrid
public import Joined.WindowMerge.OrientationEighthMoment
public import Joined.WindowMerge.PathFirstCrossing
public import Joined.WindowMerge.PathProductMean

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem product_pushforward {ι β γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype γ] [DecidableEq γ]
    (w : ι → β → ℝ) (H : β → γ) (f : (ι → γ) → ℝ) :
    (∑ x : ι → β, (∏ i, w i (x i))*f (fun i => H (x i))) =
      ∑ y : ι → γ, (∏ i, ∑ b, if H b = y i then w i b else 0)*f y := by
  classical
  let A (y : ι → γ) (i : ι) (b : β) := if H b = y i then w i b else 0
  have hA (y : ι → γ) (x : ι → β) : (∏ i, A y i (x i)) =
      if (fun i => H (x i)) = y then ∏ i, w i (x i) else 0 := by
    by_cases hx : (fun i => H (x i)) = y
    · rw [if_pos hx]
      exact Finset.prod_congr rfl fun i _ => if_pos (congrFun hx i)
    · obtain ⟨i, hi⟩ : ∃ i, H (x i) ≠ y i := by
        by_contra! hall
        exact hx (funext hall)
      rw [if_neg hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change _ = ∑ y, (∏ i, ∑ b, A y i b)*f y
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hA, ite_mul, zero_mul]
  symm
  rw [Finset.sum_eq_single (fun i => H (x i))]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

set_option maxHeartbeats 900000 in
/-- Uniform over every finite time grid, the eighth moment of the
supremum of a sum of independent one-mark compensators is bounded
at the terminal variance and maximal jump scale. -/
theorem grid_weighted_compensator_max_eighth {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ℕ)
    (w : ι → Fin (n+2) → ℝ) (p : ι → Fin (n+1) → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hmass : ∀ i, ∑ b, w i b = 1)
    (hcdf : ∀ i j, (∑ b, if b.val ≤ j.val then w i b else 0) = p i j)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j < 1)
    (c : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (hg : ∀ i, |c i/(1-p i (Fin.last n))| ≤ r)
    (hv : (∑ i, p i (Fin.last n)*(1-p i (Fin.last n))*
        (c i/(1-p i (Fin.last n)))^2) ≤ r^2) :
    let X (j : Fin (n+1)) (x : ι → Fin (n+2)) :=
      ∑ i, c i*gridMarkCompensator (p i) j (x i)
    (∑ x : ι → Fin (n+2), (∏ i, w i (x i)) *
      ((Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |X j x|))^8) ≤
      5160960*Real.exp 1*r^8 := by
  dsimp only
  let Ω := ι → Fin (n+2)
  let N := Fin.last n
  let W (x : Ω) := ∏ i, w i (x i)
  let X (j : Fin (n+1)) (x : Ω) := ∑ i, c i*gridMarkCompensator (p i) j (x i)
  let H (j : Fin (n+1)) (x : Ω) (i : ι) := gridMarkHistory j (x i)
  let M (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |X j x|)
  have hW0 (x : Ω) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i (x i)
  have hH (j k : Fin (n+1)) (hkj : k ≤ j) (x y : Ω) (he : H j x = H j y) : X k x = X k y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := grid_mark_history_prefix hkj (congrFun he i)
    rw [← grid_mark_compensator_history (p i) k (x i), hi, grid_mark_compensator_history]
  have hcond (j : Fin (n+1)) (h : Ω) :
      (∑ x, if H j x = h then W x*X N x else 0) =
        ∑ x, if H j x = h then W x*X j x else 0 := by
    have hcoord (i : ι) :
        (∑ b, if gridMarkHistory j b = h i then w i b*(c i*gridMarkCompensator (p i) N b) else 0) =
          (c i*gridMarkCompensator (p i) j (h i))*(∑ b, if gridMarkHistory j b = h i then w i b else 0) := by
      have hs := grid_mark_conditional_mean (w i) (p i) (hmass i) (hcdf i) (fun k => (hp i k).2) j (h i)
      have he (b : Fin (n+2)) : (if gridMarkHistory j b = h i then
          w i b*(c i*gridMarkCompensator (p i) N b) else 0) =
          c i*(if gridMarkHistory j b = h i then
            w i b*gridMarkCompensator (p i) N b else 0) := by split <;> ring
      rw [Finset.sum_congr rfl (fun b _ => he b), ← Finset.mul_sum, hs]
      ring
    refine (product_history_mean w (fun i b => c i*gridMarkCompensator (p i) N b)
      (gridMarkHistory j) h _ hcoord).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxe : (fun i => gridMarkHistory j (x i)) = h
    · simp only [H, hxe, ite_true, W, X]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [← congrFun hxe i, grid_mark_compensator_history]
    · simp only [H, hxe, ite_false]
  have hM0 (x : Ω) : 0 ≤ M x :=
    (abs_nonneg (X N x)).trans (Finset.le_sup' (f := fun j => |X j x|) (Finset.mem_univ N))
  let B := ∑ x, M x
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => hM0 x
  have hMB (x : Ω) : M x ≤ B := Finset.single_le_sum (fun y _ => hM0 y) (Finset.mem_univ x)
  have hmax := finite_maximal_eighth W M (fun x => |X N x|) B hB0 hW0
    (fun x => ⟨hM0 x,hMB x⟩) (fun _ => abs_nonneg _)
    (fun t _ => finite_first_crossing n H W X hW0 hH hcond t)
  let q (i : ι) := p i N
  let g (i : ι) := c i/(1-q i)
  let seen (b : Fin (n+2)) : Bool := decide (b.val ≤ n)
  let T (y : ι → Bool) := (∑ i, g i*((if y i then 1 else 0)-q i))^8
  have hX (x : Ω) : |X N x|^8 = T (fun i => seen (x i)) := by
    rw [show |X N x|^8 = (X N x)^8 by rw [show (8:ℕ)=2*4 by decide, pow_mul, sq_abs, ← pow_mul]]
    unfold X T
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hden : 1-p i N ≠ 0 := (sub_pos.mpr (hp i N).2).ne'
    change c i * (1-(if n < (x i).val then 1 else 0)/(1-p i N)) =
      c i/(1-p i N)*((if decide ((x i).val ≤ n) then 1 else 0)-p i N)
    by_cases hx : (x i).val ≤ n
    · simp only [hx, not_lt.mpr hx, ite_false, zero_div, sub_zero, decide_true, ite_true]
      field_simp [hden]
    · simp only [hx, lt_of_not_ge hx, ite_true, decide_false, Bool.false_eq_true, ite_false]
      field_simp [hden]
      <;> ring
  have hwseen (i : ι) (b : Bool) :
      (∑ a, if seen a = b then w i a else 0) = if b then q i else 1-q i := by
    cases b
    · have he (a : Fin (n+2)) :
          (if seen a = false then w i a else 0)+(if a.val ≤ N.val then w i a else 0) = w i a := by
        by_cases h : a.val ≤ n <;> simp [seen,N,h]
      have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => he a)
      rw [Finset.sum_add_distrib, hcdf, hmass] at h
      simp only [Bool.false_eq_true, ite_false, q]
      linarith
    · simp only [seen, decide_eq_true_eq, ite_true, q]
      exact hcdf i N
  simp_rw [hX] at hmax
  change (∑ x : Ω, W x*(M x)^8) ≤ _
  refine hmax.trans ?_
  change 64*(∑ x : Ω, (∏ i, w i (x i))*T (fun i => seen (x i))) ≤ _
  rw [product_pushforward]
  simp_rw [hwseen]
  have ht := independent_orientation_eighth q (fun i => ⟨(hp i N).1, (hp i N).2.le⟩)
    g r hr hg hv
  have h := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 64 by norm_num)
  exact h.trans_eq (by ring)

end
end WindowMerge
