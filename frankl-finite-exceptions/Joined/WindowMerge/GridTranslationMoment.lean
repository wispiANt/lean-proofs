module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Joined.WindowMerge.GridPathMaximal
public import Joined.WindowMerge.MarkGridLaw
public import Joined.WindowMerge.PoolTranslation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem eighth_add_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^8 ≤ 128*(a^8+b^8) := by
  have h := (convexOn_pow (𝕜 := ℝ) 8).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 256 by norm_num)
  nlinarith only [h']

theorem abs_pow_eight (x : ℝ) : |x|^8 = x^8 := by
  rw [show (8 : ℕ) = 2*4 by decide, pow_mul, sq_abs, ← pow_mul]

set_option maxHeartbeats 900000 in
/-- Conditional path supremum for the one-sided pool displacement, with
the zero-time pairs fixed. The centering is their conditional drift. -/
theorem grid_translation_centered_eighth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (t : Fin (n+1) → ℝ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (δ κ : ι → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ 2*τ) (hκ : ∀ i, 0 ≤ κ i ∧ κ i ≤ 1)
    (hclip : ∀ i, κ i*t (Fin.last n) ≤ 1/2) :
    let u := t (Fin.last n)
    let A := ∑ i, κ i*δ i
    let W (x : ι → Fin (n+2)) := ∏ i, gridMarkMass t (κ i) (x i)
    let Y (j : Fin (n+1)) (x : ι → Fin (n+2)) :=
      (∑ i, δ i*(if (x i).val ≤ j.val then 1 else 0))-t j*A
    (∑ x, W x*((Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
        (fun j => |Y j x|))^8) ≤
      (128*5160960)*Real.exp 1*(1+u^8)*((4*τ)^2+4*τ*u*A)^4 := by
  dsimp only
  let Ω := ι → Fin (n+2)
  let N := Fin.last n
  let u := t N
  let A := ∑ i, κ i*δ i
  let w (i : ι) := gridMarkMass t (κ i)
  let W (x : Ω) := ∏ i, w i (x i)
  let Y (j : Fin (n+1)) (x : Ω) :=
    (∑ i, δ i*(if (x i).val ≤ j.val then 1 else 0))-t j*A
  let p (i : ι) (j : Fin (n+1)) := κ i*t j
  let F (c : ι → ℝ) (j : Fin (n+1)) (x : Ω) :=
    ∑ i, c i*gridMarkCompensator (p i) j (x i)
  let M (c : ι → ℝ) (x : Ω) :=
    (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |F c j x|)
  let Q := (4*τ)^2+4*τ*u*A
  let r := Real.sqrt Q
  have hu : 0 ≤ u := ht0 N
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hκ i).1 (hδ i).1
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr hQ
  have hrQ : r^2 = Q := Real.sq_sqrt hQ.le
  have hpr (i : ι) (j : Fin (n+1)) : 0 ≤ p i j ∧ p i j ≤ 1/2 :=
    ⟨mul_nonneg (hκ i).1 (ht0 j), (mul_le_mul_of_nonneg_left (ht (Fin.le_last j)) (hκ i).1).trans (hclip i)⟩
  have hw (i : ι) (b : Fin (n+2)) : 0 ≤ w i b :=
    grid_mark_mass_nonneg t (κ i) (hκ i).1 ht ht0 (fun j => (hpr i j).2.trans (by norm_num)) b
  have hW (x : Ω) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i (x i)
  have hM (c : ι → ℝ) (x : Ω) : 0 ≤ M c x :=
    (abs_nonneg (F c N x)).trans
      (Finset.le_sup' (f := fun j => |F c j x|) (Finset.mem_univ N))
  have hmax (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ δ i) :
      (∑ x, W x*(M c x)^8) ≤ 5160960*Real.exp 1*r^8 := by
    apply grid_weighted_compensator_max_eighth n w p hw (fun i => grid_mark_mass_total t (κ i))
      (fun i => grid_mark_mass_cdf t (κ i)) (fun i j => ⟨(hpr i j).1, (hpr i j).2.trans_lt (by norm_num)⟩)
      c r hr
    · intro i
      have hden : 0 < 1-p i N := by linarith only [(hpr i N).2]
      rw [abs_of_nonneg (div_nonneg (hc i).1 hden.le)]
      have h4 : c i/(1-p i N) ≤ 4*τ :=
        (div_le_iff₀ hden).2 (by
          nlinarith only [(hc i).2,(hδ i).2,
            mul_nonneg hτ.le (show 0 ≤ 1/2-p i N by linarith only [(hpr i N).2])])
      refine h4.trans ?_
      nlinarith only [hrQ,show 0 ≤ 4*τ*u*A by positivity, hτ.le,hr.le,
        sq_nonneg (r-4*τ)]
    · rw [hrQ]
      calc
        _ ≤ ∑ i, 4*τ*u*(κ i*δ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hden : 0 < 1-p i N := by linarith only [(hpr i N).2]
          have he : p i N*(1-p i N)*(c i/(1-p i N))^2 = p i N*(c i)^2/(1-p i N) := by
            field_simp
          rw [he]
          have h1 : p i N*(c i)^2/(1-p i N) ≤ 2*p i N*(c i)^2 := by
            apply (div_le_iff₀ hden).2
            nlinarith only [mul_nonneg (show 0 ≤ 1-2*p i N by linarith only [(hpr i N).2])
              (mul_nonneg (hpr i N).1 (sq_nonneg (c i)))]
          have h2 : (c i)^2 ≤ 2*τ*δ i := by
            rw [pow_two]
            exact mul_le_mul ((hc i).2.trans (hδ i).2) (hc i).2 (hc i).1 (by positivity)
          refine h1.trans ?_
          nlinarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hpr i N).1),
            show p i N = κ i*u from rfl]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          change 4*τ*u*A ≤ Q
          dsimp [Q]
          linarith only [sq_nonneg (4*τ)]
  let c₂ (i : ι) := κ i*δ i
  have hc₂ (i : ι) : 0 ≤ c₂ i ∧ c₂ i ≤ δ i :=
    ⟨mul_nonneg (hκ i).1 (hδ i).1, mul_le_of_le_one_left (hδ i).1 (hκ i).2⟩
  have hdecomp (j : Fin (n+1)) (x : Ω) : Y j x = F δ j x-t j*F c₂ j x := by
    have he (i : ι) : gridMarkCompensator (p i) j (x i) =
        ((if (x i).val ≤ j.val then 1 else 0)-κ i*t j)/(1-κ i*t j) := by
      have hd : 1-κ i*t j ≠ 0 := by
        have hh := (hpr i j).2
        change κ i*t j ≤ 1/2 at hh
        linarith only [hh]
      dsimp only [gridMarkCompensator,p]
      by_cases hx : (x i).val ≤ j.val
      · simp [hx,not_lt.mpr hx,div_self hd]
      · simp only [hx,lt_of_not_ge hx,ite_false,ite_true,zero_sub]
        field_simp
        <;> ring
    have hde := translation_compensator_decomposition (Finset.univ : Finset ι) κ δ
      (fun i => if (x i).val ≤ j.val then 1 else 0) (t j)
      (fun i _ => (hpr i j).2.trans_lt (by norm_num))
    have hsum : (∑ i, δ i*(if (x i).val ≤ j.val then (1 : ℝ) else 0))-t j =
        t j*(A-1) + F δ j x - t j*F c₂ j x := by
      simpa only [F,c₂,A,he] using hde
    dsimp only [Y]
    linarith only [hsum]
  let U (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |Y j x|)
  have hU (x : Ω) : U x ≤ M δ x+u*M c₂ x := by
    apply Finset.sup'_le
    intro j _
    change |Y j x| ≤ _
    rw [hdecomp]
    have ha := abs_add_le (F δ j x) (-(t j*F c₂ j x))
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (ht0 j)] at ha
    exact ha.trans (add_le_add
      (Finset.le_sup' (f := fun k => |F δ k x|) (Finset.mem_univ j))
      (mul_le_mul (ht (Fin.le_last j))
        (Finset.le_sup' (f := fun k => |F c₂ k x|) (Finset.mem_univ j))
        (abs_nonneg _) hu))
  have hU0 (x : Ω) : 0 ≤ U x :=
    (abs_nonneg (Y N x)).trans
      (Finset.le_sup' (f := fun j => |Y j x|) (Finset.mem_univ N))
  change (∑ x, W x*(U x)^8) ≤ _
  calc
    _ ≤ ∑ x, W x*(128*((M δ x)^8+(u*M c₂ x)^8)) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hW x)
      exact (pow_le_pow_left₀ (hU0 x) (hU x) 8).trans
        (eighth_add_nonneg _ _ (hM δ x) (mul_nonneg hu (hM c₂ x)))
    _ = 128*((∑ x, W x*(M δ x)^8)+u^8*(∑ x, W x*(M c₂ x)^8)) := by
      simp only [mul_pow,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (add_le_add (hmax δ (fun i => ⟨(hδ i).1,le_rfl⟩))
          (mul_le_mul_of_nonneg_left (hmax c₂ hc₂) (pow_nonneg hu 8))) (show (0:ℝ) ≤ 128 by norm_num)
      have hr8 : r^8 = Q^4 := by rw [show (8:ℕ)=2*4 by decide, pow_mul, hrQ]
      rw [hr8] at h
      linarith only [h]

end
end WindowMerge
