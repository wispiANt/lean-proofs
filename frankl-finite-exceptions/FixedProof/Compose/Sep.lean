module

public import FixedProof.Compose.Marked
public import FixedProof.Scores.Score43b
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Smooth weights that depend on two scores are separated by one integration, so the estimates for products apply to them. -/
open Finset MeasureTheory
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N n m : ℕ}

/-- the sum of the scores of the labels in `X` -/
def sc (c : Fin N → ℝ) (X : Finset (Fin N)) : ℝ := ∑ x ∈ X, c x

/-- the signed indicator of the interval between `0` and `s` -/
noncomputable def chi (w s : ℝ) : ℝ := (if 0 < w ∧ w ≤ s then 1 else 0) - if s < w ∧ w ≤ 0 then 1 else 0

theorem chi_abs (w s : ℝ) : |chi w s| ≤ 1 := by
  unfold chi; split <;> split <;> norm_num

theorem ftc {h h1 : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h1 s) s) (hc : Continuous h1) (s : ℝ) :
    Integrable (fun w => chi w s * h1 w) ∧ h s = h 0 + ∫ w, chi w s * h1 w := by
  have key : ∀ a b : ℝ, Integrable (fun w => (if a < w ∧ w ≤ b then (1 : ℝ) else 0) * h1 w) ∧
      ∫ w, (if a < w ∧ w ≤ b then (1 : ℝ) else 0) * h1 w = ∫ w in Set.Ioc a b, h1 w := fun a b => by
    have e : (fun w => (if a < w ∧ w ≤ b then (1 : ℝ) else 0) * h1 w) = (Set.Ioc a b).indicator h1 := by
      funext w; simp only [Set.indicator, Set.mem_Ioc]; split <;> simp
    rw [e, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    exact ⟨(hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self, rfl⟩
  obtain ⟨i1, e1⟩ := key 0 s
  obtain ⟨i2, e2⟩ := key s 0
  have e : (fun w => chi w s * h1 w) = fun w => (if 0 < w ∧ w ≤ s then (1 : ℝ) else 0) * h1 w - (if s < w ∧ w ≤ 0 then (1 : ℝ) else 0) * h1 w := by
    funext w; unfold chi; ring
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, e1, e2]
  unfold intervalIntegral at f
  linarith

/-- a weight in the second variable, with a derivative dominated by an integrable function -/
structure Ker (h h1 : ℝ → ℝ → ℝ) (A : ℝ) (G : ℝ → ℝ) : Prop where
  d : ∀ t s, HasDerivAt (h t) (h1 t s) s
  c : ∀ t, Continuous (h1 t)
  b : ∀ t s, |h t s| ≤ A
  g : ∀ t s, |h1 t s| ≤ G s
  i : Integrable G

theorem Ker.G0 {h h1 : ℝ → ℝ → ℝ} {A : ℝ} {G : ℝ → ℝ} (k : Ker h h1 A G) (s : ℝ) : 0 ≤ G s := (abs_nonneg _).trans (k.g 0 s)
theorem Ker.A0 {h h1 : ℝ → ℝ → ℝ} {A : ℝ} {G : ℝ → ℝ} (k : Ker h h1 A G) : 0 ≤ A := (abs_nonneg _).trans (k.b 0 0)
theorem Ker.I0 {h h1 : ℝ → ℝ → ℝ} {A : ℝ} {G : ℝ → ℝ} (k : Ker h h1 A G) : 0 ≤ ∫ w, G w := integral_nonneg k.G0

/-- separation -/
theorem sep {h h1 : ℝ → ℝ → ℝ} {A : ℝ} {G : ℝ → ℝ} (k : Ker h h1 A G) (f f' t s t' s' : Equiv.Perm (Fin n) → ℝ) {R : ℝ}
    (h0 : |avg n m fun π => f π * h (t π) 0 - f' π * h (t' π) 0| ≤ R * A)
    (hw : ∀ w, |avg n m fun π => f π * (chi w (s π) * h1 (t π) w) - f' π * (chi w (s' π) * h1 (t' π) w)| ≤ R * G w) :
    |avg n m fun π => f π * h (t π) (s π) - f' π * h (t' π) (s' π)| ≤ R * (A + ∫ w, G w) := by
  have F := fun t s => ftc (k.d t) (k.c t) s
  have ip : ∀ π, Integrable fun w => f π * (chi w (s π) * h1 (t π) w) - f' π * (chi w (s' π) * h1 (t' π) w) := fun π =>
    ((F _ _).1.const_mul _).sub ((F _ _).1.const_mul _)
  have e : (avg n m fun π => f π * h (t π) (s π) - f' π * h (t' π) (s' π)) =
      (avg n m fun π => f π * h (t π) 0 - f' π * h (t' π) 0) +
        ∫ w, avg n m fun π => f π * (chi w (s π) * h1 (t π) w) - f' π * (chi w (s' π) * h1 (t' π) w) := by
    have e1 : (∫ w, avg n m fun π => f π * (chi w (s π) * h1 (t π) w) - f' π * (chi w (s' π) * h1 (t' π) w)) =
        avg n m fun π => ∫ w, (f π * (chi w (s π) * h1 (t π) w) - f' π * (chi w (s' π) * h1 (t' π) w)) := by
      unfold avg
      rw [integral_div, integral_finsetSum _ fun σ _ => ip σ.1]
    rw [e1, ← avg_add]
    refine avg_congr fun π _ => ?_
    rw [integral_sub ((F _ _).1.const_mul _) ((F _ _).1.const_mul _), integral_const_mul, integral_const_mul, (F (t π) (s π)).2, (F (t' π) (s' π)).2]
    ring
  rw [e, mul_add]
  refine (abs_add_le _ _).trans (add_le_add h0 ?_)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (k.i.const_mul R) (Filter.Eventually.of_forall fun w => hw w)

theorem sqrt_avg_le {f g : Equiv.Perm (Fin n) → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ π, |f π| ≤ a * |g π|) :
    √(avg n m fun π => f π ^ 2) ≤ a * √(avg n m fun π => g π ^ 2) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (avg_nonneg fun _ _ => sq_nonneg _), ← avg_mul]
  refine avg_mono fun π _ => ?_
  rw [← mul_pow, ← sq_abs (f π), ← sq_abs (a * g π), abs_mul, abs_of_nonneg ha]
  exact pow_le_pow_left₀ (abs_nonneg _) (h π) 2

variable {p₁ a : ℝ} {X Y Y' : Finset (Fin N)} {u : Fin N} {c : Fin N → ℝ} {h h1 : ℝ → ℝ → ℝ} {A : ℝ} {G : ℝ → ℝ}

/-- exchange of one label, with a weight that depends on the two sets read -/
theorem exch1 (hp : 0 < p₁) (hN : 0 < N) (hu : X ∩ Y' = {u}) (hd : Disjoint X Y) (hc : Y'.card = Y.card) (hX : p₁ * N ≤ X.card)
    (hY : p₁ * N ≤ Y.card) (hs : (X.card : ℝ) + Y.card + p₁ * N ≤ N) (k : Ker h h1 A G) (φ ψ : Finset (Fin N) → ℝ) :
    |avg N 0 fun π => (φ (π • X) * ψ (π • Y)) * h (sc c (π • X)) (sc c (π • Y)) - (φ (π • X) * ψ (π • Y')) * h (sc c (π • X)) (sc c (π • Y'))| ≤
      1 / (p₁ ^ 4 * N) * (√(avg N 0 fun π => φ (π • X) ^ 2) * √(avg N 0 fun π => ψ (π • Y) ^ 2)) * (A + ∫ w, G w) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key := list_side hp hN hd (by rw [hu, card_singleton]) hc hX hY hs
  refine sep k _ _ _ _ _ _ ?_ fun w => ?_
  · have := key (fun Z => φ Z * h (sc c Z) 0) ψ
    have e := sqrt_avg_le (n := N) (m := 0) (f := fun π => φ (π • X) * h (sc c (π • X)) 0) (g := fun π => φ (π • X)) k.A0 fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact k.b _ _
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 1; congr 1; funext π; ring
    · calc _ ≤ 1 / (p₁ ^ 4 * N) * (A * √(avg N 0 fun π => φ (π • X) ^ 2) * √(avg N 0 fun π => ψ (π • Y) ^ 2)) := by gcongr
        _ = _ := by ring
  · have := key (fun Z => φ Z * h1 (sc c Z) w) fun Z => ψ Z * chi w (sc c Z)
    have e := sqrt_avg_le (n := N) (m := 0) (f := fun π => φ (π • X) * h1 (sc c (π • X)) w) (g := fun π => φ (π • X)) (k.G0 w) fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact k.g _ _
    have e' := sqrt_avg_le (n := N) (m := 0) (f := fun π => ψ (π • Y) * chi w (sc c (π • Y))) (g := fun π => ψ (π • Y)) zero_le_one fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact chi_abs _ _
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 1; congr 1; funext π; ring
    · calc _ ≤ 1 / (p₁ ^ 4 * N) * (G w * √(avg N 0 fun π => φ (π • X) ^ 2) * (1 * √(avg N 0 fun π => ψ (π • Y) ^ 2))) := by gcongr; exact mul_nonneg (k.G0 w) (Real.sqrt_nonneg _)
        _ = _ := by ring

/-- the marked label, with a weight -/
theorem exch2 (hp : 0 < p₁) (hN : 0 < N) (hu : X ∩ Y' = {u}) (hd : Disjoint X Y) (hc : Y'.card = Y.card) (hX : p₁ * N ≤ X.card)
    (hY : p₁ * N ≤ Y.card) (hs : (X.card : ℝ) + Y.card + p₁ * N ≤ N) (ha : ∀ x, |c x| ≤ a) (k : Ker h h1 A G) (φ ψ : Finset (Fin N) → ℝ) :
    |avg N 0 fun π => (φ (π • X) * ψ (π • Y') * c (π u)) * h (sc c (π • X)) (sc c (π • Y'))| ≤
      √(avg N 0 fun π => φ (π • X) ^ 2) * (2 * a / (p₁ ^ 2 * √N) * √(avg N 0 fun π => ψ (π • Y) ^ 2) +
        1 / (p₁ * N) * √(avg N 0 fun π => ψ (π • Y) ^ 2 * sc c (π • X) ^ 2)) * (A + ∫ w, G w) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha u)
  have key := fun φ ψ => marked hp hN hu hd hc hX hY hs ha φ ψ
  have := sep (n := N) (m := 0) k (fun π => φ (π • X) * ψ (π • Y') * c (π u)) (fun _ => 0) (fun π => sc c (π • X)) (fun π => sc c (π • Y')) (fun _ => 0) (fun _ => 0)
    (R := √(avg N 0 fun π => φ (π • X) ^ 2) * (2 * a / (p₁ ^ 2 * √N) * √(avg N 0 fun π => ψ (π • Y) ^ 2) +
        1 / (p₁ * N) * √(avg N 0 fun π => ψ (π • Y) ^ 2 * sc c (π • X) ^ 2))) ?_ fun w => ?_
  · simpa only [zero_mul, sub_zero] using this
  · simp only [zero_mul, sub_zero]
    have := key (fun Z => φ Z * h (sc c Z) 0) ψ
    have e := sqrt_avg_le (n := N) (m := 0) (f := fun π => φ (π • X) * h (sc c (π • X)) 0) (g := fun π => φ (π • X)) k.A0 fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact k.b _ _
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 1; congr 1; funext π; ring
    · refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
      unfold sc; ring
  · simp only [zero_mul, sub_zero]
    have := key (fun Z => φ Z * h1 (sc c Z) w) fun Z => ψ Z * chi w (sc c Z)
    have e := sqrt_avg_le (n := N) (m := 0) (f := fun π => φ (π • X) * h1 (sc c (π • X)) w) (g := fun π => φ (π • X)) (k.G0 w) fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact k.g _ _
    have e' := sqrt_avg_le (n := N) (m := 0) (f := fun π => ψ (π • Y) * chi w (sc c (π • Y))) (g := fun π => ψ (π • Y)) zero_le_one fun π => by
      rw [abs_mul, mul_comm]; gcongr; exact chi_abs _ _
    have e2 : √(avg N 0 fun π => (ψ (π • Y) * chi w (sc c (π • Y))) ^ 2 * (∑ x ∈ π • X, c x) ^ 2) ≤
        √(avg N 0 fun π => ψ (π • Y) ^ 2 * sc c (π • X) ^ 2) := by
      refine Real.sqrt_le_sqrt (avg_mono fun π _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (chi_abs _ _)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 1; congr 1; funext π; ring
    · calc _ ≤ G w * √(avg N 0 fun π => φ (π • X) ^ 2) * (2 * a / (p₁ ^ 2 * √N) * (1 * √(avg N 0 fun π => ψ (π • Y) ^ 2)) +
          1 / (p₁ * N) * √(avg N 0 fun π => ψ (π • Y) ^ 2 * sc c (π • X) ^ 2)) := by gcongr; exact mul_nonneg (k.G0 w) (Real.sqrt_nonneg _)
        _ = _ := by ring

/-- the label at a position is replaced by the mean over a class of positions -/
theorem class_mean (f : Equiv.Perm (Fin n) → ℝ) {q : Fin n} {Z : Finset (Fin n)} (hZ : Z.Nonempty) (hf : ∀ w ∈ Z, ∀ π, f (π * Equiv.swap q w) = f π) (c : Fin n → ℝ) :
    (avg n 0 fun π => f π * c (π q)) = 1 / Z.card * avg n 0 fun π => f π * sc c (π • Z) := by
  have h1 : ∀ w ∈ Z, (avg n 0 fun π => f π * c (π q)) = avg n 0 fun π => f π * c (π w) := fun w hw => by
    rw [← avg_mul_right (all_mem (Equiv.swap q w))]
    refine avg_congr fun π _ => ?_
    rw [hf w hw, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h2 : (avg n 0 fun π => f π * sc c (π • Z)) = ∑ w ∈ Z, avg n 0 fun π => f π * c (π w) := by
    rw [← avg_sum]
    refine avg_congr fun π _ => ?_
    unfold sc; rw [smul_eq, sum_image fun _ _ _ _ h => π.injective h, mul_sum]
  rw [h2, ← sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have : (Z.card : ℝ) ≠ 0 := by exact_mod_cast hZ.card_pos.ne'
  field_simp

end Last.Comp
