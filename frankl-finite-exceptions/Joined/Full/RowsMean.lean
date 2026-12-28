module

public import Joined.Full.ClipRows
public import Joined.Short.Summary

@[expose] public section

/-! 25.3(c): the average over the rows of the tilted mean of the cutoff, for one index. -/

open Finset Window WindowMerge LastTools WindowTree WindowRanks WindowShort
open scoped BigOperators Pointwise

namespace WindowFull

variable {a : Parameters} {b : Split a}

theorem expectation_univ {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    expectation (univ : Finset Ω) f = 𝔼 x, f x := by
  unfold expectation; rw [expect_eq_sum_div_card]

theorem tiltMean_add {m N : ℕ} (w : Fin m → ℝ) (u : Fin N → ℝ) (T₁ : Row m) (T₂ : Row N)
    (F G : OrderPair m N → ℝ) :
    tiltMean w u T₁ T₂ (fun p => F p + G p) = tiltMean w u T₁ T₂ F + tiltMean w u T₁ T₂ G := by
  unfold tiltMean
  simp only [mul_add, expect_add_distrib, add_div]

theorem tiltMean_mul {m N : ℕ} {w : Fin m → ℝ} {u : Fin N → ℝ} (T₁ : Row m) (T₂ : Row N)
    (f : Equiv.Perm (Fin m) → ℝ) (g : Equiv.Perm (Fin N) → ℝ) :
    tiltMean w u T₁ T₂ (fun p => f p.1 * g p.2) =
      ((𝔼 x, markWeight w T₁ x * f x) / 𝔼 x, markWeight w T₁ x) *
        ((𝔼 y, markWeight u T₂ y * g y) / 𝔼 y, markWeight u T₂ y) := by
  unfold tiltMean
  rw [div_mul_div_comm]
  congr 1
  rw [expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun y _ => by ring

/-- The part of `Σ signedCoeff · partInclusion` inside and outside. -/
theorem inclusion_parts (hm : b.m ≤ a.n) (c w : Fin a.n → ℝ) (N₁ N₂ : ℕ) :
    ∑ x, signedCoeff b.m c x * partInclusion b w N₁ N₂ x =
      (∑ x, c (insideLabel hm x) * wincl univ (fun y => w (insideLabel hm y)) N₁ {x}) -
        ∑ x, c (outsideLabel hm x) * wincl univ (fun y => w (outsideLabel hm y)) N₂ {x} := by
  rw [sum_partInclusion, ← map_outsideLabel_univ hm, ← map_insideLabel_univ hm,
    sum_wincl_map, sum_wincl_map, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [signedCoeff, if_pos (show (insideLabel hm x).val < b.m from x.isLt)]
  · refine sum_congr rfl fun x _ => ?_
    rw [signedCoeff, if_neg (show ¬ (outsideLabel hm x).val < b.m from
      not_lt.mpr (Nat.le_add_right _ _)), neg_mul]

theorem partTilt_weightAt {n m r N : ℕ} {ι : Fin m ↪ Fin n} {A : Row n} (hA : univ.map ι = A)
    {w : Fin n → ℝ} {D τ : ℝ} (hD : 0 < D) (hr : 0 < r) (hm : 0 < m)
    (hs : 24 * (((N : ℝ) + r) / m) ≤ 1) (h : PartTilt A r w N D τ) :
    WeightAt (fun y => w (ι y)) r D (((N : ℝ) + r) / m) τ := by
  subst hA
  have hc : ((univ.map ι).card : ℝ) = m := by simp
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [hc] at h₂ h₃
  rw [sum_map] at h₃
  exact ⟨hD, by positivity, hs, hr, fun x => h₁ _ (mem_map_of_mem _ (mem_univ x)),
    fun x y => h₂ _ (mem_map_of_mem _ (mem_univ x)) _ (mem_map_of_mem _ (mem_univ y)), h₃⟩

/-- The two error terms: the residual of the linear projection, and the difference between the
sampling fractions of the marked and of the free slots. -/
noncomputable def rowsError (b : Split a) (tI tO N₁ N₂ : ℕ) (G R V : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (3 * G) - 1) * R) +
    (((tI : ℝ) - N₁) / (a.r * b.K) + ((tO : ℝ) - N₂) / (a.r * b.g)) *
      Real.sqrt ((Real.exp G - 1) * V)

set_option maxHeartbeats 1200000 in
theorem rows_mean (hm : b.m ≤ a.n) {D : Family a.n} {M L tI tO : ℕ} {μ : ℝ} {c : Fin a.n → ℝ}
    (hc : CenteredOnParts b c) {w : Fin a.n → ℝ} {N₁ N₂ : ℕ} {D₀ ρ₁ ρ₂ τ R V : ℝ}
    (hw : WeightAt (fun y => w (insideLabel hm y)) a.r D₀ ρ₁ τ)
    (hu : WeightAt (fun y => w (outsideLabel hm y)) a.r D₀ ρ₂ τ) (hr : 10 ≤ a.r) (hK : 1 ≤ b.K)
    (hLM : L ≤ M) (hLK : 20 * L ≤ b.K) (hg : 8 ≤ b.g) (hMg : 8 * M ≤ b.g) (hL : 1 ≤ L)
    (hLg : 20 * L ≤ b.g) (hm₁ : 19 * (a.r * b.K) ≤ 20 * b.m) (hN₁ : 19 * (a.r * b.g) ≤ 20 * b.N)
    (em : b.m = a.r * b.K + tI) (eN : b.N + tO = a.r * b.g) (hN₁t : N₁ ≤ tI) (hN₂t : N₂ ≤ tO)
    (c₁ : (N₁ : ℝ) ≤ ρ₁ * b.m) (c₂ : (N₂ : ℝ) ≤ ρ₂ * b.N)
    (hres₀ : (𝔼 o : ChainOrders b, cutoffResidual b D M L μ c o) = 0)
    (hres : (𝔼 o : ChainOrders b, (cutoffResidual b D M L μ c o)^2) ≤ R)
    (hVI : (𝔼 π : Equiv.Perm (Fin b.m), (∑ i ∈ firstPositions b.m b.K, c (insideLabel hm (π i)))^2)
      ≤ V)
    (hVO : (𝔼 π : Equiv.Perm (Fin b.N), (∑ i ∈ firstPositions b.N b.g, c (outsideLabel hm (π i)))^2)
      ≤ V)
    (row : ℕ → ℝ) (T₁ : ℕ → Row b.m) (T₂ : ℕ → Row b.N) (i k : ℕ → ℕ)
    (h₁ : ∀ j < a.r, (T₁ j).card = N₁) (h₂ : ∀ j < a.r, (T₂ j).card = N₂)
    (h₃ : ∀ j < a.r, ∀ x ∈ T₁ j, b.K + L ≤ x.val)
    (h₄ : ∀ j < a.r, ∀ x ∈ T₂ j, x.val < i j ∨ b.g + M ≤ x.val) (h₅ : ∀ j < a.r, i j + L ≤ b.g)
    (h₆ : ∀ j < a.r, (T₂ j ∩ firstPositions b.N (i j)).card = k j)
    (h₇ : ∀ j < a.r, (k j : ℝ) ≤ 3 * ρ₂ * b.g) (h₈ : ∑ j ∈ range a.r, k j = 2 * N₂)
    (hrow : ∀ j < a.r, tiltMean (fun y => w (insideLabel hm y)) (fun y => w (outsideLabel hm y))
      (T₁ j) (T₂ j) (fun o => (familyCutoff b D M L o : ℝ)) ≤ row j) :
    μ - (∑ x, signedCoeff b.m c x * partInclusion b w N₁ N₂ x) / a.r ≤
      (∑ j ∈ range a.r, row j) / a.r +
        rowsError b tI tO N₁ N₂ (tiltConstant D₀ * τ^2) R V := by
  set wI : Fin b.m → ℝ := fun y => w (insideLabel hm y)
  set wO : Fin b.N → ℝ := fun y => w (outsideLabel hm y)
  set G := tiltConstant D₀ * τ^2
  set S₁ := ∑ x, c (insideLabel hm x) * wincl univ wI N₁ {x}
  set S₂ := ∑ x, c (outsideLabel hm x) * wincl univ wO N₂ {x}
  set X := Real.sqrt ((Real.exp (3 * G) - 1) * R)
  set Y := Real.sqrt ((Real.exp G - 1) * V)
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hK₀ : (0 : ℝ) < b.K := by exact_mod_cast hK
  have hg₀ : (0 : ℝ) < b.g := by exact_mod_cast (show 0 < b.g by omega)
  have hcI : ∑ x, c (insideLabel hm x) = 0 := by rw [← hc.1, ← map_insideLabel_univ hm, sum_map]
  have hcO : ∑ x, c (outsideLabel hm x) = 0 := by rw [← hc.2, ← map_outsideLabel_univ hm, sum_map]
  have small {N n : ℕ} {ρ : ℝ} (hρ : 24 * ρ ≤ 1) (h : (N : ℝ) ≤ ρ * n) : 24 * N ≤ n := by
    have : (24 : ℝ) * N ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have q₁ := small hw.small c₁
  have q₂ := small hu.small c₂
  have hrK : 10 * b.K ≤ a.r * b.K := Nat.mul_le_mul_right _ hr
  have hrg : 10 * b.g ≤ a.r * b.g := Nat.mul_le_mul_right _ hr
  have em' : (b.m : ℝ) = a.r * b.K + tI := by exact_mod_cast em
  have eN' : (b.N : ℝ) + tO = a.r * b.g := by exact_mod_cast eN
  have t₁ : (N₁ : ℝ) ≤ tI := by exact_mod_cast hN₁t
  have t₂ : (N₂ : ℝ) ≤ tO := by exact_mod_cast hN₂t
  have hmN : (0 : ℝ) < b.m - N₁ := by nlinarith [mul_pos hr₀ hK₀]
  have hNN : (0 : ℝ) < b.N - N₂ := by
    have : ((N₂ + 1 : ℕ) : ℝ) ≤ b.N := by exact_mod_cast (show N₂ + 1 ≤ b.N by omega)
    push_cast at this; linarith
  have b₁ : (b.K : ℝ) / (b.m - N₁) * |S₁| ≤ Y :=
    inclusion_bound hw hr hK hm₁ c₁ hcI hVI
  have b₂ : (b.g : ℝ) / (b.N - N₂) * |S₂| ≤ Y :=
    inclusion_bound hu hr (by omega) hN₁ c₂ hcO hVO
  -- one row
  have hone (j : ℕ) (hj : j < a.r) :
      μ - (b.K : ℝ) / (b.m - N₁) * S₁ +
        ((k j : ℝ) / N₂ - ((b.g : ℝ) - k j) / (b.N - N₂)) * S₂ - X ≤ row j := by
    refine le_trans ?_ (hrow j hj)
    have hW₁ (T : Row b.m) : (𝔼 x, markWeight wI T x) ≠ 0 :=
      (expect_pos (fun x _ => markWeight_pos hw.weight_pos T x) univ_nonempty).ne'
    have hW₂ (T : Row b.N) : (𝔼 x, markWeight wO T x) ≠ 0 :=
      (expect_pos (fun x _ => markWeight_pos hu.weight_pos T x) univ_nonempty).ne'
    have e : (fun o : ChainOrders b => (familyCutoff b D M L o : ℝ)) = fun o =>
        (μ * 1 + (∑ x ∈ firstPositions b.m b.K, c (insideLabel hm (o.1 x))) * 1) +
          (1 * (∑ x ∈ firstPositions b.N b.g, c (outsideLabel hm (o.2 x))) +
            cutoffResidual b D M L μ c o) := by
      funext o
      unfold cutoffResidual
      rw [row_score_split hm]; ring
    have m₀ := tiltMean_mul (w := wI) (u := wO) (T₁ j) (T₂ j) (fun _ => μ) fun _ => 1
    have m₁ := tiltMean_mul (w := wI) (u := wO) (T₁ j) (T₂ j)
      (fun x => ∑ i ∈ firstPositions b.m b.K, c (insideLabel hm (x i))) fun _ => 1
    have m₂ := tiltMean_mul (w := wI) (u := wO) (T₁ j) (T₂ j) (fun _ => 1)
      fun y => ∑ i ∈ firstPositions b.N b.g, c (outsideLabel hm (y i))
    simp only [mul_one, ← expect_mul, div_self (hW₁ _), div_self (hW₂ _), one_mul,
      mul_div_cancel_left₀ _ (hW₁ _)] at m₀ m₁ m₂
    have p₁ := tilt_positions hw.weight_pos hcI (T₁ j) (firstPositions b.m b.K)
      (by rw [h₁ j hj]; omega)
    have p₂ := tilt_positions hu.weight_pos hcO (T₂ j) (firstPositions b.N b.g)
      (by rw [h₂ j hj]; omega)
    have d₁ : T₁ j ∩ firstPositions b.m b.K = ∅ := by
      ext x
      simp only [mem_inter, firstPositions, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h, h'⟩
      have := h₃ j hj x h
      omega
    have d₂ : T₂ j ∩ firstPositions b.N b.g = T₂ j ∩ firstPositions b.N (i j) := by
      ext x
      simp only [mem_inter, firstPositions, mem_filter, mem_univ, true_and]
      refine and_congr_right fun h => ?_
      have h₄' := h₄ j hj x h
      have h₅' := h₅ j hj
      omega
    rw [d₁, h₁ j hj, firstPositions_card (by omega), card_empty] at p₁
    rw [d₂, h₂ j hj, h₆ j hj, firstPositions_card (by omega)] at p₂
    have hr' := tilt_centred (K := b.K) (g := b.g) (M := M) (L := L) hw hu hr hK hLM hLK hg hMg hL
      hLg hm₁ hN₁ (h₃ j hj) (h₄ j hj) (h₅ j hj) (by rw [h₁ j hj]; exact c₁)
      (by rw [h₂ j hj]; exact c₂) (by rw [h₆ j hj]; exact h₇ j hj) (residual_clip hm D M L μ c)
      hres₀ hres
    rw [e, tiltMean_add, tiltMean_add, tiltMean_add]
    simp only [mul_one, one_mul]
    rw [m₀, m₁, m₂, p₁, p₂]
    have := (abs_le.mp hr').1
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_sub]
    linarith
  have hsum := sum_le_sum fun j (hj : j ∈ range a.r) => hone j (mem_range.mp hj)
  have hS₂ : (N₂ : ℝ) = 0 → S₂ = 0 := by
    intro h
    have : N₂ = 0 := by exact_mod_cast h
    dsimp only [S₂]
    rw [this]
    simp [wincl_zero]
  have hk : ∑ j ∈ range a.r, (k j : ℝ) = 2 * N₂ := by exact_mod_cast h₈
  have hleft : ∑ j ∈ range a.r, (μ - (b.K : ℝ) / (b.m - N₁) * S₁ +
        ((k j : ℝ) / N₂ - ((b.g : ℝ) - k j) / (b.N - N₂)) * S₂ - X) =
      a.r * μ - (a.r * b.K) / (b.m - N₁) * S₁ +
        (2 * (N₂ : ℝ) / N₂ - (a.r * b.g - 2 * N₂) / (b.N - N₂)) * S₂ - a.r * X := by
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_sub_distrib,
      ← sum_div, ← sum_div, sum_sub_distrib, hk]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hleft] at hsum
  have e₁ : (a.r * b.K : ℝ) / (b.m - N₁) * S₁ = S₁ - ((tI : ℝ) - N₁) / (b.m - N₁) * S₁ := by
    field_simp; rw [em']; ring
  have e₂ : (2 * (N₂ : ℝ) / N₂ - (a.r * b.g - 2 * N₂) / (b.N - N₂)) * S₂ =
      S₂ - ((tO : ℝ) - N₂) / (b.N - N₂) * S₂ := by
    rcases eq_or_ne (N₂ : ℝ) 0 with h | h
    · rw [hS₂ h]; ring
    · rw [mul_div_assoc, div_self h, ← eN']; field_simp; ring
  rw [e₁, e₂] at hsum
  have f₁ : -(((tI : ℝ) - N₁) / (b.m - N₁) * S₁) ≤ ((tI : ℝ) - N₁) / b.K * Y := by
    have : ((tI : ℝ) - N₁) / (b.m - N₁) * |S₁| =
        ((tI : ℝ) - N₁) / b.K * ((b.K : ℝ) / (b.m - N₁) * |S₁|) := by field_simp
    have h' := mul_le_mul_of_nonneg_left b₁
      (show 0 ≤ ((tI : ℝ) - N₁) / b.K from div_nonneg (by linarith) hK₀.le)
    have h'' := mul_le_mul_of_nonneg_left (neg_abs_le S₁)
      (show 0 ≤ ((tI : ℝ) - N₁) / (b.m - N₁) from div_nonneg (by linarith) hmN.le)
    linarith
  have f₂ : ((tO : ℝ) - N₂) / (b.N - N₂) * S₂ ≤ ((tO : ℝ) - N₂) / b.g * Y := by
    have : ((tO : ℝ) - N₂) / (b.N - N₂) * |S₂| =
        ((tO : ℝ) - N₂) / b.g * ((b.g : ℝ) / (b.N - N₂) * |S₂|) := by field_simp
    have h' := mul_le_mul_of_nonneg_left b₂
      (show 0 ≤ ((tO : ℝ) - N₂) / b.g from div_nonneg (by linarith) hg₀.le)
    have h'' := mul_le_mul_of_nonneg_left (le_abs_self S₂)
      (show 0 ≤ ((tO : ℝ) - N₂) / (b.N - N₂) from div_nonneg (by linarith) hNN.le)
    linarith
  rw [inclusion_parts hm]
  change μ - (S₁ - S₂) / a.r ≤ _
  have hfin : a.r * μ - (S₁ - S₂) ≤ (∑ j ∈ range a.r, row j) + a.r * X +
      (((tI : ℝ) - N₁) / b.K + ((tO : ℝ) - N₂) / b.g) * Y := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hfin hr₀.le
  unfold rowsError
  refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
  · field_simp
  · change _ = _ + (X + _ * Y)
    have hg' := hg₀.ne'
    have hK' := hK₀.ne'
    have hr' := hr₀.ne'
    field_simp
    ring

end WindowFull
