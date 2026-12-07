module

public import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped BigOperators

namespace LPCheck

variable {E T I : Type*} [Fintype E] [Fintype T] [Fintype I]

def dot (a b : I → ℝ) : ℝ := ∑ i, a i * b i

private theorem continuous_dot (a : I → ℝ) : Continuous (dot a) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private theorem dot_combo (a x z : I → ℝ) (s t : ℝ) :
    dot a (s • x + t • z) = s * dot a x + t * dot a z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i hi; ring)

private theorem saddleBox (c : ℝ) (hc : 0 ≤ c)
    (f : (E → ℝ) → (T → ℝ) → ℝ)
    (left : ∀ x, ∃ k a, ∀ y, f y x = k + dot a y)
    (right : ∀ y, ∃ k a, ∀ x, f y x = k + dot a x) :
    ∃ y ∈ Icc (0 : E → ℝ) 2, ∃ x ∈ Icc (0 : T → ℝ) (fun _ => c),
      IsSaddlePointOn (Icc (0 : E → ℝ) 2) (Icc (0 : T → ℝ) (fun _ => c)) f y x := by
  have hE : (0 : E → ℝ) ≤ 2 := fun _ => by norm_num
  have hT : (0 : T → ℝ) ≤ fun _ => c := fun _ => hc
  refine Sion.exists_isSaddlePointOn (nonempty_Icc.mpr hE) (convex_Icc ..) isCompact_Icc
    ?_ ?_ (convex_Icc ..) (nonempty_Icc.mpr hT) isCompact_Icc ?_ ?_
  · intro x _
    obtain ⟨k, a, ha⟩ := left x
    simp only [ha]
    exact (continuous_const.add (continuous_dot a)).continuousOn.lowerSemicontinuousOn
  · intro x _
    obtain ⟨k, a, ha⟩ := left x
    apply ConvexOn.quasiconvexOn
    refine ⟨convex_Icc .., ?_⟩
    intro y _ z _ s t _ _ hst
    simp only [ha, dot_combo, smul_eq_mul]
    nlinarith only [congrArg (fun r : ℝ => r * k) hst]
  · intro y _
    obtain ⟨k, a, ha⟩ := right y
    simp only [ha]
    exact (continuous_const.add (continuous_dot a)).continuousOn.upperSemicontinuousOn
  · intro y _
    obtain ⟨k, a, ha⟩ := right y
    apply ConcaveOn.quasiconcaveOn
    refine ⟨convex_Icc .., ?_⟩
    intro x _ z _ s t _ _ hst
    simp only [ha, dot_combo, smul_eq_mul]
    nlinarith only [congrArg (fun r : ℝ => r * k) hst]

private theorem dot_update_sub [DecidableEq I] (a z : I → ℝ) (i : I) (r : ℝ) :
    dot a (Function.update z i r) - dot a z = a i * (r - z i) := by
  simp only [dot, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [mul_sub]
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

omit [Fintype I] in
private theorem update_box [DecidableEq I] {c : ℝ} {z : I → ℝ}
    (hz : z ∈ Icc 0 (fun _ => c)) (i : I) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ c) :
    Function.update z i r ∈ Icc 0 (fun _ => c) := by
  constructor <;> intro j <;> by_cases h : j = i
  · simpa [h] using hr
  · simpa [Function.update_of_ne h] using hz.1 j
  · simpa [h] using hr'
  · simpa [Function.update_of_ne h] using hz.2 j

private theorem dot_max_signs {c : ℝ} (hc : 0 ≤ c) (a z : I → ℝ)
    (hz : z ∈ Icc 0 (fun _ => c)) (h : ∀ q ∈ Icc 0 (fun _ => c), dot a q ≤ dot a z)
    (i : I) : (0 < z i → 0 ≤ a i) ∧ (z i < c → a i ≤ 0) := by
  classical
  constructor
  · intro hi
    have hh := h _ (update_box hz i le_rfl hc)
    rw [← sub_nonpos, dot_update_sub] at hh
    by_contra! hn
    exact hh.not_gt (mul_pos_of_neg_of_neg hn (by linarith))
  · intro hi
    have hh := h _ (update_box hz i hc le_rfl)
    rw [← sub_nonpos, dot_update_sub] at hh
    by_contra! hn
    exact hh.not_gt (mul_pos hn (sub_pos.mpr hi))

private theorem sum_swap_mul (A : E → T → ℝ) (y : E → ℝ) (x : T → ℝ) :
    dot y (fun e => dot (A e) x) = dot (fun t => ∑ e, y e * A e t) x := by
  simp only [dot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem isLPDuality (A : E → T → ℝ) (w : E → ℝ)
    (hbin : ∀ e t, A e t = 0 ∨ A e t = 1)
    (hcol : ∀ t, ∃ e, A e t = 1) (hw : ∀ e, 0 ≤ w e) :
    ∃ (x : T → ℝ) (y : E → ℝ),
      (∀ t, 0 ≤ x t) ∧ (∀ e, dot (A e) x ≤ w e) ∧
      (∀ e, 0 ≤ y e) ∧ (∀ t, 1 ≤ ∑ e, y e * A e t) ∧
      (∑ t, x t) = dot y w ∧
      (∀ e, 0 < y e → dot (A e) x = w e) ∧
      (∀ t, 0 < x t → (∑ e, y e * A e t) = 1) := by
  classical
  have hA (e t) : 0 ≤ A e t := by rcases hbin e t with h | h <;> simp [h]
  let B := (∑ e, w e) + 1
  have hB (e : E) : w e < B := by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hw j) (Finset.mem_univ e)
    dsimp [B]
    linarith
  have hB₀ : 0 ≤ B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun e _ => hw e]
  let load (x : T → ℝ) (e : E) := dot (A e) x
  let price (y : E → ℝ) (t : T) := ∑ e, y e * A e t
  let f (y : E → ℝ) (x : T → ℝ) := (∑ t, x t) + dot (fun e => w e - load x e) y
  have hf (y : E → ℝ) (x : T → ℝ) :
      f y x = dot y w + dot (fun t => 1 - price y t) x := by
    have h₁ : dot (fun e => w e - load x e) y = dot y w - dot y (load x) := by
      simp only [dot, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i hi; ring)
    have h₂ : dot (fun t => 1 - price y t) x = (∑ t, x t) - dot (price y) x := by
      simp [dot, sub_mul, Finset.sum_sub_distrib]
    dsimp only [f]
    rw [h₁, h₂, show dot y (load x) = dot (price y) x from sum_swap_mul A y x]
    ring
  obtain ⟨y, hy, x, hx, hs⟩ := saddleBox B hB₀ f
    (fun x => ⟨_, _, fun _ => rfl⟩) (fun y => ⟨_, _, hf y⟩)
  have xsign (t : T) := dot_max_signs hB₀ (fun t => 1 - price y t) x hx
    (by intro q hq; simpa only [hf, add_le_add_iff_left] using hs y hy q hq) t
  have ysign (e : E) := dot_max_signs (by norm_num : 0 ≤ (2 : ℝ)) (fun e => load x e - w e) y hy
    (by
      intro q hq
      have he (z : E → ℝ) : dot (fun e => load x e - w e) z =
          -dot (fun e => w e - load x e) z := by
        simp only [dot, sub_mul, Finset.sum_sub_distrib, neg_sub]
      have h := hs q hq x hx
      simp only [f, add_le_add_iff_left] at h
      simpa only [he, neg_le_neg_iff] using h) e
  have hload (e : E) : load x e ≤ w e := by
    by_contra! ho
    have hy2 : y e = 2 := le_antisymm (hy.2 e) (le_of_not_gt fun h =>
      (ysign e).2 h |>.not_gt (sub_pos.mpr ho))
    have hpos : 0 < load x e := (hw e).trans_lt ho
    have hex : ∃ t, 0 < A e t * x t := by
      by_contra! hn
      exact hpos.not_ge (Finset.sum_nonpos fun t _ => hn t)
    obtain ⟨t, ht⟩ := hex
    have hxt : 0 < x t := by
      by_contra! hn
      exact ht.not_ge (mul_nonpos_of_nonneg_of_nonpos (hA e t) hn)
    have hAet : 0 < A e t := by
      by_contra! hn
      exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg hn hxt.le)
    have hOne := (hbin e t).resolve_left hAet.ne'
    have lower : y e * A e t ≤ price y t :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hy.1 j) (hA j t)) (Finset.mem_univ e)
    rw [hy2, hOne, mul_one] at lower
    linarith only [lower, (xsign t).1 hxt]
  have cover (t : T) : 1 ≤ price y t := by
    obtain ⟨e, he⟩ := hcol t
    have ht : x t ≤ load x e := by
      have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hA e j) (hx.1 j))
        (Finset.mem_univ t)
      simpa [he, load, dot] using h
    linarith only [(xsign t).2 ((ht.trans (hload e)).trans_lt (hB e))]
  have hsat (e : E) (he : 0 < y e) : load x e = w e := by
    linarith only [hload e, (ysign e).1 he]
  have htight (t : T) (ht : 0 < x t) : price y t = 1 := by
    linarith only [cover t, (xsign t).1 ht]
  refine ⟨x, y, hx.1, hload, hy.1, cover, ?_, hsat, htight⟩
  have hzero (e : E) : (w e - load x e) * y e = 0 := by
    rcases (hy.1 e).eq_or_lt with he | he
    · simp [← he]
    · simp [hsat e he]
  have hzero' (t : T) : (1 - price y t) * x t = 0 := by
    rcases (hx.1 t).eq_or_lt with ht | ht
    · simp [← ht]
    · simp [htight t ht]
  simpa [f, dot, hzero, hzero'] using hf y x

theorem weakDuality (A : E → T → ℝ) (w y : E → ℝ) (x : T → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hload : ∀ e, dot (A e) x ≤ w e)
    (hy : ∀ e, 0 ≤ y e) (hcover : ∀ t, 1 ≤ ∑ e, y e * A e t) :
    (∑ t, x t) ≤ dot y w := by
  calc
    (∑ t, x t) ≤ dot (fun t => ∑ e, y e * A e t) x :=
      Finset.sum_le_sum fun t _ => by simpa using mul_le_mul_of_nonneg_right (hcover t) (hx t)
    _ = dot y (fun e => dot (A e) x) := (sum_swap_mul A y x).symm
    _ ≤ dot y w := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hload e) (hy e)

theorem existsOptimalPair (A : E → T → ℝ) (w : E → ℝ)
    (hbin : ∀ e t, A e t = 0 ∨ A e t = 1)
    (hcol : ∀ t, ∃ e, A e t = 1) (hw : ∀ e, 0 ≤ w e) :
    ∃ (x : T → ℝ) (y : E → ℝ),
      (∀ t, 0 ≤ x t) ∧ (∀ e, dot (A e) x ≤ w e) ∧
      (∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ 1) ∧ (∀ t, 1 ≤ ∑ e, y e * A e t) ∧
      (∑ t, x t) = dot y w ∧
      (∀ e, 0 < y e → dot (A e) x = w e) ∧
      (∀ t, 0 < x t → (∑ e, y e * A e t) = 1) ∧
      (∀ q : T → ℝ, (∀ t, 0 ≤ q t) → (∀ e, dot (A e) q ≤ w e) →
        (∑ t, q t) ≤ (∑ t, x t)) ∧
      (∀ q : E → ℝ, (∀ e, 0 ≤ q e) → (∀ t, 1 ≤ ∑ e, q e * A e t) →
        dot y w ≤ dot q w) := by
  obtain ⟨x, y, hx, hload, hy, hcover, heq, hsat, htight⟩ := isLPDuality A w hbin hcol hw
  let z (e : E) := min (y e) 1
  have hz (e : E) : 0 ≤ z e := le_min (hy e) zero_le_one
  have hzcover (t : T) : 1 ≤ ∑ e, z e * A e t := by
    by_cases h : ∃ e, A e t = 1 ∧ 1 ≤ y e
    · obtain ⟨e, ha, hye⟩ := h
      have hb := Finset.single_le_sum (f := fun e => z e * A e t)
        (fun e _ => mul_nonneg (hz e) (by rcases hbin e t with he | he <;> simp [he]))
        (Finset.mem_univ e)
      simpa [z, ha, min_eq_right hye] using hb
    · push Not at h
      convert hcover t using 1
      apply Finset.sum_congr rfl
      intro e _
      rcases hbin e t with ha | ha
      · simp [ha]
      · simp [z, min_eq_left (h e ha).le]
  have hzle (t : T) : (∑ e, z e * A e t) ≤ ∑ e, y e * A e t := by
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_right (min_le_left ..)
    rcases hbin e t with he | he <;> simp [he]
  have hzeq : (∑ t, x t) = dot z w := by
    apply le_antisymm (weakDuality A w z x hx hload hz hzcover)
    rw [heq]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (min_le_left ..) (hw e)
  refine ⟨x, z, hx, hload, hz, fun e => min_le_right .., hzcover, hzeq, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact hsat e (he.trans_le (min_le_left ..))
  · intro t ht
    exact le_antisymm ((hzle t).trans_eq (htight t ht)) (hzcover t)
  · intro q hq hqload
    rw [hzeq]
    exact weakDuality A w z q hq hqload hz hzcover
  · intro q hq hqcover
    rw [← hzeq]
    exact weakDuality A w q x hx hload hq hqcover

theorem accounting (A : E → T → ℝ) (w y : E → ℝ) (x : T → ℝ) (p : ℝ → ℝ) (C : ℝ)
    (hp : p 0 = 0) (hx : ∀ t, 0 ≤ x t) (hy : ∀ e, 0 ≤ y e)
    (hsat : ∀ e, 0 < y e → dot (A e) x = w e)
    (hpay : ∀ t, 0 < x t → (∑ e, p (y e) * A e t) ≤ C) :
    dot (fun e => p (y e)) w ≤ C * (∑ t, x t) := by
  calc
    dot (fun e => p (y e)) w = dot (fun e => p (y e)) (fun e => dot (A e) x) := by
      apply Finset.sum_congr rfl
      intro e _
      rcases (hy e).eq_or_lt with he | he
      · simp [← he, hp]
      · simp only [hsat e he]
    _ = dot (fun t => ∑ e, p (y e) * A e t) x := sum_swap_mul A _ x
    _ ≤ C * (∑ t, x t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      rcases (hx t).eq_or_lt with ht | ht
      · simp [← ht]
      · exact mul_le_mul_of_nonneg_right (hpay t ht) ht.le

#print axioms existsOptimalPair
#print axioms accounting

end LPCheck
