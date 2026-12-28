module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def weightedMean {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ :=
  ∑ i, w i * f i

private theorem interpolate {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    weightedMean w (fun i => |f i| ^ (17/8 : ℝ)) ≤
      (weightedMean w (fun i => (f i)^2)) ^ (15/16 : ℝ) *
      (weightedMean w (fun i => (f i)^4)) ^ (1/16 : ℝ) := by
  let a (i : ι) := (w i * (f i)^2) ^ (15/16 : ℝ)
  let b (i : ι) := (w i * (f i)^4) ^ (1/16 : ℝ)
  have hpos2 (i : ι) : 0 ≤ w i * (f i)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have hpos4 (i : ι) : 0 ≤ w i * (f i)^4 := mul_nonneg (hw i) (by positivity)
  have hh : Real.HolderConjugate (16/15) 16 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := a) (g := b) hh
    (fun i _ => Real.rpow_nonneg (hpos2 i) _)
    (fun i _ => Real.rpow_nonneg (hpos4 i) _)
  have ha (i : ι) : a i ^ (16/15 : ℝ) = w i * (f i)^2 := by
    dsimp only [a]
    rw [← Real.rpow_mul (hpos2 i)]
    norm_num
  have hb (i : ι) : b i ^ (16 : ℝ) = w i * (f i)^4 := by
    dsimp only [b]
    rw [← Real.rpow_mul (hpos4 i)]
    norm_num
  have hab (i : ι) : a i * b i = w i * |f i| ^ (17/8 : ℝ) := by
    have hsq : (f i)^2 = |f i|^2 := (sq_abs (f i)).symm
    have hfour : (f i)^4 = |f i|^4 := by
      calc
        _ = ((f i)^2)^2 := by ring
        _ = _ := by rw [hsq]; ring
    dsimp only [a, b]
    rw [hsq, hfour]
    rw [Real.mul_rpow (hw i) (by positivity), Real.mul_rpow (hw i) (by positivity)]
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (hw i) (by norm_num) (by norm_num)]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [ha, hb, hab, weightedMean] at h ⊢
  convert h using 2; norm_num

/-- Single-coordinate estimate in §11.1, with `p = 17/8`. Every atom of the
finite probability space has mass at least a quarter. -/
theorem three_atom_estimate {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 1/4 ≤ w i) (hs : ∑ i, w i = 1) :
    let a := weightedMean w f
    let Tf (i : ι) := a + (4/5 : ℝ) * (f i - a)
    (weightedMean w (fun i => |Tf i| ^ (17/8 : ℝ))) ^ (16/17 : ℝ) ≤
      weightedMean w (fun i => (f i)^2) := by
  dsimp only
  let a := weightedMean w f
  let g (i : ι) := f i - a
  let B := weightedMean w (fun i => (g i)^2)
  let t (i : ι) := a + (4/5 : ℝ) * g i
  change (weightedMean w (fun i => |t i| ^ (17/8 : ℝ))) ^ (16/17 : ℝ) ≤ _
  have hw0 (i : ι) : 0 ≤ w i := by linarith [hw i]
  have hg : weightedMean w g = 0 := by
    simp only [weightedMean, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    change a - a = 0
    ring
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))
  have hgi (i : ι) : (g i)^2 ≤ 4*B := by
    have hi : w i * (g i)^2 ≤ B :=
      Finset.single_le_sum (f := fun j => w j * (g j)^2)
        (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _)) (Finset.mem_univ i)
    nlinarith [mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (g i))]
  have hconst (c : ℝ) : weightedMean w (fun _ => c) = c := by
    simp [weightedMean, ← Finset.sum_mul, hs]
  have hlin (c : ℝ) : weightedMean w (fun i => c * g i) = 0 := by
    simp only [weightedMean] at hg ⊢
    simp_rw [mul_left_comm (w _) c, ← Finset.mul_sum, hg, mul_zero]
  have hquad (c : ℝ) : weightedMean w (fun i => c * (g i)^2) = c * B := by
    change _ = c * ∑ i, w i * (g i)^2
    simp_rw [weightedMean, mul_left_comm (w _) c, ← Finset.mul_sum]
  have hadd (u v : ι → ℝ) :
      weightedMean w (fun i => u i + v i) = weightedMean w u + weightedMean w v := by
    simp [weightedMean, mul_add, Finset.sum_add_distrib]
  have h2 (k : ℝ) : weightedMean w (fun i => (a+k*g i)^2) = a^2+k^2*B := by
    simp_rw [show ∀ x : ℝ, (a+k*x)^2 = a^2 + (2*a*k)*x + k^2*x^2 by
      intro; ring, hadd, hconst, hlin, hquad, add_zero]
  have hf (i : ι) : f i = a + 1*g i := by dsimp [g]; ring
  have hf2 : weightedMean w (fun i => (f i)^2) = a^2+B := by
    calc
      _ = weightedMean w (fun i => (a+1*g i)^2) := by simp only [← hf]
      _ = _ := by simpa using h2 1
  have ht2 : weightedMean w (fun i => (t i)^2) = a^2+(16/25)*B := by
    calc
      _ = a^2+(4/5)^2*B := h2 (4/5)
      _ = _ := by ring
  have hpoint (i : ι) : (t i)^4 ≤
      a^4 + (4*a^3*(4/5))*g i + (6*a^2+9*B)*(g i)^2 := by
    dsimp [t]
    have hm := mul_nonneg (sq_nonneg (a-g i)) (sq_nonneg (g i))
    have hbb := mul_le_mul_of_nonneg_right (hgi i) (sq_nonneg (g i))
    nlinarith [mul_nonneg hB (sq_nonneg (g i)), mul_nonneg (sq_nonneg a) (sq_nonneg (g i))]
  have ht4 : weightedMean w (fun i => (t i)^4) ≤ (a^2+3*B)^2 := by
    calc
      _ ≤ weightedMean w (fun i =>
          a^4 + (4*a^3*(4/5))*g i + (6*a^2+9*B)*(g i)^2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw0 i))
      _ = _ := by rw [hadd, hadd, hconst, hlin, hquad]; ring
  have hT4 : 0 ≤ weightedMean w (fun i => (t i)^4) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) (by positivity))
  have h2n : 0 ≤ a^2+(16/25)*B := by positivity
  have h4n : 0 ≤ a^2+3*B := by positivity
  have hI := interpolate w t hw0
  rw [ht2] at hI
  have hT : (weightedMean w (fun i => |t i| ^ (17/8 : ℝ))) ^ (16/17 : ℝ) ≤
      (a^2+(16/25)*B) ^ (15/17 : ℝ) * (a^2+3*B) ^ (2/17 : ℝ) := by
    calc
      _ ≤ ((a^2+(16/25)*B) ^ (15/16 : ℝ) * ((a^2+3*B)^2) ^ (1/16 : ℝ)) ^ (16/17 : ℝ) := by
        apply Real.rpow_le_rpow
        · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) (by positivity))
        · exact hI.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT4 ht4 (by norm_num))
            (Real.rpow_nonneg h2n _))
        · norm_num
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2n,
          ← Real.rpow_mul (sq_nonneg _), ← Real.rpow_natCast_mul h4n]
        norm_num
  rw [hf2]
  refine hT.trans ((Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 15/17) (w₂ := 2/17) (by norm_num) (by norm_num) h2n h4n (by norm_num)).trans ?_)
  linarith


private theorem mixed_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (u : κ → ℝ) (F : ι → κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ j, 0 ≤ u j) (hF : ∀ i j, 0 ≤ F i j) :
    (∑ j, u j * (∑ i, w i * F i j) ^ (17/16 : ℝ)) ^ (16/17 : ℝ) ≤
      ∑ i, w i * (∑ j, u j * F i j ^ (17/16 : ℝ)) ^ (16/17 : ℝ) := by
  classical
  let q : ℝ := 17/16
  have hq : 1 ≤ q := by norm_num [q]
  let G (i : ι) (j : κ) := u j ^ (1/q) * (w i * F i j)
  have hG (i : ι) (j : κ) : 0 ≤ G i j :=
    mul_nonneg (Real.rpow_nonneg (hu j) _) (mul_nonneg (hw i) (hF i j))
  have hbase (P : κ → ℝ) (hP : ∀ j, 0 ≤ P j) (j : κ) :
      (u j ^ (1/q) * P j) ^ q = u j * P j ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hu j) _) (hP j), ← Real.rpow_mul (hu j),
      one_div_mul_cancel (by positivity : q ≠ 0), Real.rpow_one]
  have hfinite (s : Finset ι) :
      (∑ j, (∑ i ∈ s, G i j)^q) ^ (1/q) ≤
        ∑ i ∈ s, (∑ j, G i j ^ q) ^ (1/q) := by
    induction s using Finset.induction_on with
    | empty => simp [q]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := G i)
        (g := fun j => ∑ k ∈ s, G k j) hq
        (fun j _ => hG i j) (fun j _ => Finset.sum_nonneg (fun k _ => hG k j))).trans
          (add_le_add_right ih _)
  have hrow (i : ι) :
      (∑ j, G i j ^ q) ^ (1/q) = w i * (∑ j, u j * F i j ^ q) ^ (1/q) := by
    simp_rw [G, hbase _ (fun j => mul_nonneg (hw i) (hF i j)),
      Real.mul_rpow (hw i) (hF i _), ← mul_assoc, mul_comm (u _) (w i ^ q),
      mul_assoc, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (Real.rpow_nonneg (hF i j) _)),
      ← Real.rpow_mul (hw i), mul_one_div_cancel (by positivity : q ≠ 0), Real.rpow_one]
  have hleft (j : κ) :
      (∑ i, G i j)^q = u j * (∑ i, w i * F i j)^q := by
    simp_rw [G, ← Finset.mul_sum]
    exact hbase _ (fun k => Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hF i k))) j
  have h := hfinite Finset.univ
  simp_rw [hrow, hleft] at h
  simpa [q, one_div_div] using h

/-- §11.1 tensor step at `p = 17/8`. Two operators known to be
`L² → Lᵖ` contractions on their respective factors remain so on the product
with independent weights. Iterating the step gives finite tensor products. -/
theorem tensor_estimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (u : κ → ℝ) (T : (ι → ℝ) → ι → ℝ) (S : (κ → ℝ) → κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ j, 0 ≤ u j)
    (hT : ∀ f, (weightedMean w (fun i => |T f i| ^ (17/8 : ℝ))) ^ (16/17 : ℝ)
      ≤ weightedMean w (fun i => (f i)^2))
    (hS : ∀ f, (weightedMean u (fun j => |S f j| ^ (17/8 : ℝ))) ^ (16/17 : ℝ)
      ≤ weightedMean u (fun j => (f j)^2))
    (F : ι → κ → ℝ) :
    (∑ j, u j * weightedMean w
      (fun i => |T (fun k => S (F k) j) i| ^ (17/8 : ℝ))) ^ (16/17 : ℝ) ≤
      ∑ i, w i * weightedMean u (fun j => (F i j)^2) := by
  let A (j : κ) := weightedMean w (fun i => |T (fun k => S (F k) j) i| ^ (17/8 : ℝ))
  let B (j : κ) := ∑ i, w i * (S (F i) j)^2
  change (∑ j, u j * A j) ^ (16/17 : ℝ) ≤ _
  have hA (j : κ) : 0 ≤ A j :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
  have hB (j : κ) : A j ≤ B j ^ (17/16 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hA j) (16/17))
      (hT (fun k => S (F k) j)) (show 0 ≤ (17/16 : ℝ) by norm_num)
    rw [← Real.rpow_mul (hA j)] at h
    norm_num at h
    exact h
  calc
    _ ≤ (∑ j, u j * B j ^ (17/16 : ℝ)) ^ (16/17 : ℝ) :=
      Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => mul_nonneg (hu j) (hA j)))
        (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hB j) (hu j))) (by norm_num)
    _ ≤ ∑ i, w i * (∑ j, u j * ((S (F i) j)^2) ^ (17/16 : ℝ)) ^ (16/17 : ℝ) :=
      mixed_norm w u (fun i j => (S (F i) j)^2) hw hu (fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simp_rw [← sq_abs (S (F i) _), ← Real.rpow_natCast_mul (abs_nonneg _)]
      norm_num
      exact hS (F i)

end

end WindowMerge
