module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable section

namespace Diffuse

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def countPrefix {n : ℕ} (X : Finset (Fin n)) (j : ℕ) : ℕ :=
  (X.filter fun i => i.val < j).card

def slice (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

example : (slice 5 2).card = 10 := by decide
example : countPrefix ({0, 2, 4} : Finset (Fin 5)) 3 = 2 := by decide

def prefixVec (n j : ℕ) : Vec n :=
  WithLp.toLp 2 fun i => (if i.val < j then 1 else 0) - (j : ℝ) / n

private theorem prefixBit_sum {M y : ℕ} (hy : y ≤ M) :
    (∑ k : Fin M, if k.val < y then (1 : ℝ) else 0) = y := by
  have hfilter : (Finset.range M).filter (fun k => k < y) = Finset.range y := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ k ∈ Finset.range M, if k < y then (1 : ℝ) else 0 :=
      Fin.sum_univ_eq_sum_range (fun k => if k < y then (1 : ℝ) else 0) M
    _ = y := by rw [← Finset.sum_filter, hfilter]; simp

theorem prefixVec_covariance {M i j : ℕ} (hM : 0 < M) (hij : i ≤ j) (hj : j ≤ M) :
    inner ℝ (prefixVec M i) (prefixVec M j) = (i : ℝ) * (1 - (j : ℝ) / M) := by
  let A (k : Fin M) : ℝ := if k.val < i then 1 else 0
  let B (k : Fin M) : ℝ := if k.val < j then 1 else 0
  let a : ℝ := (i : ℝ) / M
  let b : ℝ := (j : ℝ) / M
  have hprod (k : Fin M) : A k * B k = A k := by
    by_cases hi : k.val < i
    · have hj' := hi.trans_le hij
      simp [A, B, hi, hj']
    · simp [A, hi]
  have hA : ∑ k, A k = i := prefixBit_sum (hij.trans hj)
  have hB : ∑ k, B k = j := prefixBit_sum hj
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ k, (A k - a) * (B k - b)) = (i : ℝ) * (1 - b)
  calc
    _ = ∑ k, (A k - b * A k - a * B k + a * b) := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = A k * B k - b * A k - a * B k + a * b := by ring
        _ = _ := by rw [hprod]
    _ = (i : ℝ) * (1 - b) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hA, hB]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a, b]
      field_simp
      ring

theorem prefixVec_shift_nonpos {M y : ℕ} {i j : Fin M} (hij : i < j) :
    inner ℝ (prefixVec M y) (EuclideanSpace.single j 1 - EuclideanSpace.single i 1) ≤ 0 := by
  rw [inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul]
  change ((if j.val < y then (1 : ℝ) else 0) - (y : ℝ) / M) -
    ((if i.val < y then (1 : ℝ) else 0) - (y : ℝ) / M) ≤ 0
  by_cases hj : j.val < y
  · have hi : i.val < y := Nat.lt_trans hij hj
    simp [hj, hi]
  · by_cases hi : i.val < y <;> simp [hj, hi]

theorem prefixVec_inner_const {M y : ℕ} (hM : 0 < M) (hy : y ≤ M) (c : ℝ) :
    inner ℝ (prefixVec M y) (WithLp.toLp 2 (fun _ : Fin M => c) : Vec M) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ k : Fin M, ((if k.val < y then (1 : ℝ) else 0) - (y : ℝ) / M) * c) = 0
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, prefixBit_sum hy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [mul_div_cancel₀ _ hM', sub_self, zero_mul]

theorem sqrt_sampling_variance_gap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1 / 2) (hb' : b ≤ 1 / 2) :
    |Real.sqrt (b * (1 - b)) - Real.sqrt (a * (1 - a))| ≤
      3 * |Real.sqrt b - Real.sqrt a| := by
  let x := Real.sqrt b
  let y := Real.sqrt a
  let s := Real.sqrt (1 - b)
  let t := Real.sqrt (1 - a)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hx' : x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hy' : y ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs' : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs₀ : (1 / 2 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have ht₀ : (1 / 2 : ℝ) ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have hfactor : |s - t| * (s + t) = |b - a| := by
    rw [← abs_of_nonneg (add_nonneg hs ht), ← abs_mul]
    have heq : (s - t) * (s + t) = -(b - a) := by
      have hs₂ : s ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
      have ht₂ : t ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
      nlinarith
    rw [heq, abs_neg]
  have habs : |s - t| ≤ |b - a| := by
    calc
      |s - t| = |s - t| * 1 := (mul_one _).symm
      _ ≤ |s - t| * (s + t) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |b - a| := hfactor
  have hdiff : |b - a| ≤ 2 * |x - y| := by
    have heq : (x - y) * (x + y) = b - a := by
      have hx₂ : x ^ 2 = b := Real.sq_sqrt hb
      have hy₂ : y ^ 2 = a := Real.sq_sqrt ha
      nlinarith
    rw [← heq, abs_mul, abs_of_nonneg (add_nonneg hx hy), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [Real.sqrt_mul hb, Real.sqrt_mul ha]
  change |x * s - y * t| ≤ 3 * |x - y|
  have heq : x * s - y * t = (x - y) * s + y * (s - t) := by ring
  rw [heq]
  calc
    _ ≤ |(x - y) * s| + |y * (s - t)| := abs_add_le _ _
    _ = |x - y| * s + y * |s - t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hy]
    _ ≤ |x - y| + |s - t| := by
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs')
        (mul_le_of_le_one_left (abs_nonneg _) hy')
    _ ≤ 3 * |x - y| := by linarith

def priceTarget (q N : ℕ) (η : ℝ) : Set ((Fin q → ℝ) × Vec N) :=
  {z | (∀ j, η ≤ z.1 j) ∧ z.2 = 0}

theorem price_moment_separation {q N : ℕ} (η : ℝ) (Q : Set ((Fin q → ℝ) × Vec N))
    (hQ : Convex ℝ Q) (hCompact : IsCompact Q) (hDisj : Disjoint Q (priceTarget q N η)) :
    ∃ (F : ((Fin q → ℝ) × Vec N) →L[ℝ] ℝ) (u : ℝ),
      (∀ z ∈ Q, F z < u) ∧ u < F ((fun _ => η), 0) ∧
      ∀ j : Fin q, 0 ≤ F (Pi.single j 1, 0) := by
  classical
  have hConvex : Convex ℝ (priceTarget q N η) := by
    intro x hx y hy a b ha hb hab
    change (∀ j, η ≤ x.1 j) ∧ x.2 = 0 at hx
    change (∀ j, η ≤ y.1 j) ∧ y.2 = 0 at hy
    change (∀ j, η ≤ a * x.1 j + b * y.1 j) ∧ a • x.2 + b • y.2 = 0
    refine ⟨fun j => ?_, by simp [hx.2, hy.2]⟩
    calc
      η = a * η + b * η := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x.1 j + b * y.1 j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) ha)
          (mul_le_mul_of_nonneg_left (hy.1 j) hb)
  have hClosed : IsClosed (priceTarget q N η) := by
    have hdecomp : priceTarget q N η =
        (⋂ j : Fin q, {z | η ≤ (z : (Fin q → ℝ) × Vec N).1 j}) ∩ {z | z.2 = 0} := by
      ext z
      simp [priceTarget]
    rw [hdecomp]
    have hcoord (j : Fin q) : Continuous (fun z : (Fin q → ℝ) × Vec N => z.1 j) :=
      (continuous_apply j : Continuous (fun p : Fin q → ℝ => p j)).comp continuous_fst
    exact (isClosed_iInter fun j => isClosed_le continuous_const (hcoord j)).inter
      (isClosed_eq continuous_snd continuous_const)
  obtain ⟨F, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hQ hCompact hConvex hClosed hDisj
  let base : (Fin q → ℝ) × Vec N := ((fun _ => η), 0)
  have hbase : base ∈ priceTarget q N η := ⟨fun _ => le_rfl, rfl⟩
  refine ⟨F, u, hu, huv.trans (hv base hbase), fun j => ?_⟩
  let direction : (Fin q → ℝ) × Vec N := (Pi.single j 1, 0)
  change 0 ≤ F direction
  by_contra! hneg
  let t : ℝ := (F base - v + 1) / (-F direction)
  have ht : 0 ≤ t := div_nonneg (by linarith [hv base hbase]) (by linarith)
  have hline : base + t • direction ∈ priceTarget q N η := by
    change (∀ k, η ≤ η + t * (Pi.single j 1 : Fin q → ℝ) k) ∧ (0 : Vec N) + t • 0 = 0
    refine ⟨fun k => ?_, by simp⟩
    by_cases hk : k = j
    · subst k
      simpa using ht
    · simp [Pi.single_eq_of_ne hk]
  have hsep := hv _ hline
  rw [map_add, map_smul] at hsep
  change v < F base + t * F direction at hsep
  have heq : t * (-F direction) = F base - v + 1 :=
    div_mul_cancel₀ _ (by linarith)
  linarith

def gammaCoefficient (n : ℕ) : ℤ :=
  4 ^ n - ((n : ℤ) - 1) * 3 ^ n - 3 * n - 1

theorem gamma_coefficients :
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 → gammaCoefficient n = 0) ∧
      ∀ n : ℕ, 5 ≤ n → 0 < gammaCoefficient n := by
  have recurrence (n : ℕ) :
      gammaCoefficient (n + 1) =
        4 * gammaCoefficient n + 3 ^ n * ((n : ℤ) - 4) + 9 * n := by
    simp only [gammaCoefficient, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  constructor
  · intro n hn hn'
    interval_cases n <;> decide
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
        rw [recurrence]
        have hbound : (4 : ℤ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        have hterm : (0 : ℤ) ≤ 3 ^ n * ((n : ℤ) - 4) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hbound)
        have hn' : (0 : ℤ) ≤ n := by positivity
        linarith

def correctionVec (M : ℕ) (σ : ℝ) (f : ℕ → ℝ) : Vec M :=
  WithLp.toLp 2 fun i => (f (i.val + 1) - f i.val) / σ

theorem correction_prefix {M : ℕ} (σ : ℝ) (f : ℕ → ℝ) (hσ : σ ≠ 0)
    (h₀ : f 0 = 0) (hM : f M = 0) :
    (∑ i : Fin M, (correctionVec M σ f) i) = 0 ∧
    ∀ y ≤ M, σ * inner ℝ (prefixVec M y) (correctionVec M σ f) = f y := by
  have hsum (y : ℕ) :
      (∑ i ∈ Finset.range y, (f (i + 1) - f i) / σ) = (f y - f 0) / σ := by
    rw [← Finset.sum_div, Finset.sum_range_sub]
  have hcenter : (∑ i : Fin M, correctionVec M σ f i) = 0 := by
    simpa only [correctionVec, WithLp.ofLp_toLp, ← Fin.sum_univ_eq_sum_range, hM, h₀,
      sub_self, zero_div] using hsum M
  refine ⟨hcenter, fun y hy => ?_⟩
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change σ * (∑ i : Fin M, ((if i.val < y then (1 : ℝ) else 0) - (y : ℝ) / M) *
    correctionVec M σ f i) = f y
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcenter, mul_zero, sub_zero]
  have hpart :
      (∑ i : Fin M, (if i.val < y then (1 : ℝ) else 0) * correctionVec M σ f i) =
        (f y - f 0) / σ := by
    classical
    let inc : Fin y ↪ Fin M := ⟨fun i => ⟨i.val, i.isLt.trans_le hy⟩,
      fun i j hij => Fin.ext (congrArg (fun x : Fin M => x.val) hij)⟩
    have hfilter : Finset.univ.filter (fun i : Fin M => i.val < y) = Finset.univ.map inc := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, hj⟩
        rw [← hj]
        exact j.isLt
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hfilter, Finset.sum_map]
    change (∑ i : Fin y, (f (i.val + 1) - f i.val) / σ) = _
    simpa only [← Fin.sum_univ_eq_sum_range] using hsum y
  rw [hpart, h₀, sub_zero, mul_div_cancel₀]
  exact hσ

def centeredPrefix {M : ℕ} (X : Finset (Fin M)) (a : ℝ) (y : ℕ) : ℝ :=
  (countPrefix X y : ℝ) - a * y

def gaussianSection {M : ℕ} (D : Finset (Finset (Fin M))) (a σ : ℝ)
    (e : ℕ → ℝ) : Set (Vec M) :=
  {g | ∃ X ∈ D, ∀ y ≤ M, σ * inner ℝ (prefixVec M y) g - e y ≤ centeredPrefix X a y}

theorem gaussianSection_isClosed {M : ℕ} (D : Finset (Finset (Fin M))) (a σ : ℝ)
    (e : ℕ → ℝ) : IsClosed (gaussianSection D a σ e) := by
  have hrepr : gaussianSection D a σ e =
      ⋃ X ∈ D, ⋂ y : ℕ, ⋂ (_ : y ≤ M),
        {g : Vec M | σ * inner ℝ (prefixVec M y) g - e y ≤ centeredPrefix X a y} := by
    ext g
    simp [gaussianSection]
  rw [hrepr]
  apply isClosed_biUnion_finset
  intro X _
  refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  exact isClosed_le
    ((continuous_const.mul (continuous_const.inner continuous_id)).sub continuous_const)
    continuous_const

def enlargedSection {M : ℕ} (E : Set (Vec M)) (h : Vec M) (B : Set (Vec M)) :
    Set (Vec M) :=
  {g | ∃ g₀ ∈ E, ∃ w ∈ B, g = g₀ - h + w}

theorem gaussianSection_add {M : ℕ} (D : Finset (Finset (Fin M))) (a σ : ℝ)
    (e : ℕ → ℝ) (v : Vec M) (hσ : 0 ≤ σ)
    (hv : ∀ y ≤ M, inner ℝ (prefixVec M y) v ≤ 0) :
    ∀ g ∈ gaussianSection D a σ e, g + v ∈ gaussianSection D a σ e := by
  intro g hg
  rcases hg with ⟨X, hX, hprefix⟩
  refine ⟨X, hX, fun y hy => ?_⟩
  rw [inner_add_right, mul_add]
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hσ (hv y hy)
  linarith [hprefix y hy]

theorem enlargedSection_add {M : ℕ} (D : Finset (Finset (Fin M))) (a σ : ℝ)
    (e : ℕ → ℝ) (v h : Vec M) (B : Set (Vec M)) (hσ : 0 ≤ σ)
    (hv : ∀ y ≤ M, inner ℝ (prefixVec M y) v ≤ 0) :
    ∀ g ∈ enlargedSection (gaussianSection D a σ e) h B,
      g + v ∈ enlargedSection (gaussianSection D a σ e) h B := by
  intro g hg
  rcases hg with ⟨g₀, hg₀, w, hw, rfl⟩
  refine ⟨g₀ + v, gaussianSection_add D a σ e v hσ hv g₀ hg₀, w, hw, ?_⟩
  abel

theorem gaussianSection_lower_bound {M : ℕ} (D : Finset (Finset (Fin M))) (a σ H : ℝ)
    (e : ℕ → ℝ) (h : Vec M) (B : Set (Vec M))
    (hbudget : ∀ y ≤ M, ∀ w ∈ B, e y - σ * inner ℝ (prefixVec M y) h +
      σ * inner ℝ (prefixVec M y) w ≤ H) :
    ∀ g ∈ enlargedSection (gaussianSection D a σ e) h B,
      ∃ X ∈ D, ∀ y ≤ M, σ * inner ℝ (prefixVec M y) g - H ≤ centeredPrefix X a y := by
  intro g hg
  rcases hg with ⟨g₀, ⟨X, hX, hprefix⟩, w, hw, rfl⟩
  refine ⟨X, hX, fun y hy => ?_⟩
  rw [inner_add_right, inner_sub_right, mul_add, mul_sub]
  linarith [hprefix y hy, hbudget y hy w hw]

theorem zero_sum_obstruction {M r : ℕ} (D : Finset (Finset (Fin M))) (a σ H lam : ℝ)
    (E : Set (Vec M)) (hr : 0 < r) (hH : H < lam)
    (hWitness : ∀ X : Fin r → Finset (Fin M), (∀ i, X i ∈ D) →
      ∃ y ≤ M, (∑ i, centeredPrefix (X i) a y) ≤ -(r : ℝ) * lam)
    (hCarrier : ∀ g ∈ E,
      ∃ X ∈ D, ∀ y ≤ M, σ * inner ℝ (prefixVec M y) g - H ≤ centeredPrefix X a y) :
    ∀ g : Fin r → Vec M, (∀ i, g i ∈ E) → ∑ i, g i ≠ 0 := by
  intro g hg hzero
  choose X hX hprefix using fun i => hCarrier (g i) (hg i)
  obtain ⟨y, hy, hwitness⟩ := hWitness X hX
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hprefix i y hy)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, hzero,
    inner_zero_right, mul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, zero_sub] at hsum
  have hpositive : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  linarith [mul_lt_mul_of_pos_left hH hpositive]

open scoped symmDiff in
theorem mass_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E T : Set Ω) (hE : MeasurableSet E) (hT : MeasurableSet T) :
    μ.real (E ∆ T) = 2 * μ.real (E \ T) + μ.real T - μ.real E := by
  rw [measureReal_symmDiff_eq hE hT]
  have he := measureReal_sdiff_add_inter (μ := μ) (s := E) hT
  have ht := measureReal_sdiff_add_inter (μ := μ) (s := T) hE
  rw [Set.inter_comm T E] at ht
  linarith

open scoped symmDiff in
theorem mass_sandwich_tendsto {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (E T : (i : ℕ) → Set (Ω i)) (b : ℕ → ℝ) (β : ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hT : ∀ i, MeasurableSet (T i))
    (hLower : ∀ᶠ i in atTop, b i ≤ (μ i).real (E i))
    (hLowerLimit : Tendsto b atTop (𝓝 β))
    (hTest : Tendsto (fun i => (μ i).real (T i)) atTop (𝓝 β))
    (hExcess : Tendsto (fun i => (μ i).real (E i \ T i)) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real (E i ∆ T i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (μ i).real (E i)) atTop (𝓝 β) := by
  have hbound : Tendsto (fun i => 2 * (μ i).real (E i \ T i) + (μ i).real (T i) - b i)
      atTop (𝓝 0) := by
    simpa using ((hExcess.const_mul 2).add hTest).sub hLowerLimit
  have hsymm : Tendsto (fun i => (μ i).real (E i ∆ T i)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hLower.mono fun i hi => by rw [mass_sandwich (μ i) _ _ (hE i) (hT i)]; linarith)
      hbound
  refine ⟨hsymm, ?_⟩
  have hlimit := ((hExcess.const_mul 2).add hTest).sub hsymm
  simp only [mul_zero, zero_add, sub_zero] at hlimit
  convert hlimit using 1
  ext i
  rw [mass_sandwich (μ i) _ _ (hE i) (hT i)]
  ring

end Diffuse
