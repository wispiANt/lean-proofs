module

public import LargeN.OneLevel
public import LargeN.FracDefs2

@[expose] public section

/-!
# Two good levels

`Hs f T` says that `f` is integrable on `(0, ∞)` with integral `T`. The error `σ` at a level is at
most a combination `τ` of steps `1_{μ < t}`, so only steps are integrated. Instead of averaging
over three intervals we compare `τ(λ) + τ(λ/16) + τ(λ/4)` with `|P_λ|` and integrate over `λ`.
-/

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace LargeN

/-- `f` is integrable on `(0, ∞)` with integral `T`. -/
def Hs (f : ℝ → ℝ) (T : ℝ) : Prop :=
  IntegrableOn f (Set.Ioi 0) ∧ ∫ x in Set.Ioi (0 : ℝ), f x = T

/-- The step `1_{μ < t}`. -/
def stp (t μ : ℝ) : ℝ := if μ < t then 1 else 0

lemma Hs.add {f g : ℝ → ℝ} {S T : ℝ} (hf : Hs f S) (hg : Hs g T) :
    Hs (fun x => f x + g x) (S + T) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma Hs.mul {f : ℝ → ℝ} {T : ℝ} (hf : Hs f T) (c : ℝ) : Hs (fun x => c * f x) (c * T) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

lemma Hs.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {T : ι → ℝ} (h : ∀ i ∈ s, Hs (f i) (T i)) :
    Hs (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, T i) :=
  ⟨integrable_finset_sum s fun i hi => (h i hi).1, by
    rw [integral_finset_sum s fun i hi => (h i hi).1]; exact sum_congr rfl fun i hi => (h i hi).2⟩

lemma Hs.nonneg {f : ℝ → ℝ} {T : ℝ} (hf : Hs f T) (h : ∀ x, 0 < x → 0 ≤ f x) : 0 ≤ T := by
  rw [← hf.2]; exact setIntegral_nonneg measurableSet_Ioi h

/-- Rescaling the level. -/
lemma Hs.scale {f : ℝ → ℝ} {T : ℝ} (hf : Hs f T) {c : ℝ} (hc : 0 < c) :
    Hs (fun x => f (c * x)) (c⁻¹ * T) := by
  constructor
  · have := (integrableOn_Ioi_comp_mul_left_iff f 0 hc).2 (by simpa using hf.1)
    exact this
  · have := integral_comp_mul_left_Ioi f 0 hc
    rw [this, mul_zero, hf.2, smul_eq_mul]

lemma hs_stp (t : ℝ) : Hs (stp t) (max 0 t) := by
  have e : stp t = (Set.Iio t).indicator fun _ => (1 : ℝ) := by
    ext x; simp [stp, Set.indicator_apply]
  have e2 : Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 t := by ext; simp [and_comm]
  constructor
  · rw [e, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, e2]
    exact integrable_const _
  · rw [e, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, e2]
    simp [max_comm]

variable {V : Type} [Fintype V] {adj G : V → V → Prop} {z : V → V → ℝ} {K : ℝ}

/-- A count of values above `μ` is a sum of steps. -/
lemma card_stp {ι : Type*} (s : Finset ι) (t : ι → ℝ) (μ : ℝ) :
    (#{i ∈ s | μ < t i} : ℝ) = ∑ i ∈ s, stp (t i) μ := by
  simp only [stp]; rw [card_filter]; push_cast; rfl

lemma hs_card {ι : Type*} (s : Finset ι) (t : ι → ℝ) :
    Hs (fun μ => (#{i ∈ s | μ < t i} : ℝ)) (∑ i ∈ s, max 0 (t i)) := by
  simp only [card_stp]; exact Hs.sum s fun i _ => hs_stp (t i)

/-- Common out-neighbours and common in-neighbours in `G`. -/
def cn (adj G : V → V → Prop) (x x' : V) : Finset V :=
  {y | G x y ∧ G x' y ∧ (adj x y ∧ adj x' y ∨ adj y x ∧ adj y x')}

lemma j_eq (h : IsTour adj) (hG : ∀ x y, G x y → G y x) (hz : ∀ x y, z x y = z y x)
    (μ : ℝ) (x x' : V) :
    jp (lev adj G z μ) x x' + jm (lev adj G z μ) x x' =
      #{y ∈ cn adj G x x' | μ < min (z x y) (z x' y)} := by
  unfold jp jm
  rw [← Nat.cast_add, ← card_union_of_disjoint]
  · congr 2; ext y
    have a1 := hG x y; have a2 := hG y x; have a3 := hG x' y; have a4 := hG y x'
    simp only [cn, mem_union, mem_filter, mem_univ, true_and, lt_min_iff]
    simp only [lev, hz y x, hz y x']
    tauto
  · refine disjoint_left.2 fun y hy hy' => ?_
    simp only [mem_filter, mem_univ, true_and] at hy hy'
    exact h.asymm hy.1.1 hy'.1.1

/-- The integrand of a `G`-pair in "Negative arcs". -/
def cc (adj G : V → V → Prop) (z : V → V → ℝ) (K : ℝ) (x x' : V) (μ : ℝ) : ℝ :=
  stp (-z x x' / 2) μ + K⁻¹ * ∑ y ∈ cn adj G x x',
    (stp (min (z x y) (z x' y)) μ + -1 * stp (min (min (z x y) (z x' y)) (-z x x' / 2)) μ)

/-- `s₁` plus the sum of `w`. -/
lemma s1_add (h : IsTour adj) (hG : ∀ x y, G x y → G y x) (hz : ∀ x y, z x y = z y x) (μ : ℝ) :
    s1 (lev adj G z μ) G K z μ + ∑ p ∈ Gp G, ww (lev adj G z μ) K p.1 p.2 =
      ∑ p ∈ Gp G, cc adj G z K p.1 p.2 μ := by
  rw [s1, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [j_eq h hG hz, card_stp, cc]
  by_cases hp : z p.1 p.2 < -2 * μ
  · have h1 : μ < -z p.1 p.2 / 2 := by linarith
    have : ∀ y, stp (min (z p.1 y) (z p.2 y)) μ +
        -1 * stp (min (min (z p.1 y) (z p.2 y)) (-z p.1 p.2 / 2)) μ = 0 := fun y => by
      simp only [stp, lt_min_iff, h1, and_true]; ring
    rw [if_pos hp, sum_congr rfl fun y _ => this y]; simp [stp, h1]
  · have h1 : ¬ μ < -z p.1 p.2 / 2 := by linarith
    have : ∀ y, stp (min (min (z p.1 y) (z p.2 y)) (-z p.1 p.2 / 2)) μ = 0 := fun y => by
      simp [stp, lt_min_iff, h1]
    simp only [this, if_neg hp]
    simp only [stp, h1, if_false]; simp; ring

/-- The integral of `cc`. -/
def CC (adj G : V → V → Prop) (z : V → V → ℝ) (K : ℝ) (x x' : V) : ℝ :=
  max 0 (-z x x' / 2) + K⁻¹ * ∑ y ∈ cn adj G x x',
    (max 0 (min (z x y) (z x' y)) + -1 * max 0 (min (min (z x y) (z x' y)) (-z x x' / 2)))

lemma hs_cc (x x' : V) : Hs (cc adj G z K x x') (CC adj G z K x x') :=
  (hs_stp _).add ((Hs.sum _ fun _ _ => (hs_stp _).add ((hs_stp _).mul _)).mul _)

lemma zT_triple (hz : ∀ x y, z x y = z y x) {x y w : V} (h1 : x ≠ y) (h2 : x ≠ w) (h3 : y ≠ w) :
    zT z {x, y, w} = z x y + z x w + z y w := by
  have e : ({x, y, w} : Finset V).offDiag = {(x, y), (x, w), (y, x), (y, w), (w, x), (w, y)} := by
    ext ⟨a, b⟩
    simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, h⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  rw [zT, e]
  repeat rw [sum_insert (by simp [h1, h2, h3, h1.symm, h2.symm, h3.symm])]
  rw [sum_singleton]
  simp only [hz y x, hz w x, hz w y]; ring

/-- The triples `(x, x', y)` with `y` a common neighbour of the `G`-pair `x x'`. -/
def cnT (adj G : V → V → Prop) : Finset (Σ _ : V × V, V) :=
  (Gp G).sigma fun p => cn adj G p.1 p.2

lemma cnT_ne (h : IsTour adj) (hG : ∀ x, ¬ G x x) {q : Σ _ : V × V, V} (hq : q ∈ cnT adj G) :
    q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2 := by
  simp only [cnT, mem_sigma, Gp, cn, mem_filter, mem_univ, true_and] at hq
  exact ⟨fun e => hG _ (e ▸ hq.1), fun e => hG _ (e ▸ hq.2.1), fun e => hG _ (e ▸ hq.2.2.1)⟩

lemma cnT_mem (h : IsTour adj) (hs : ∀ x y, G x y → G y x) (hG : ∀ x, ¬ G x x)
    {q : Σ _ : V × V, V} (hq : q ∈ cnT adj G) : ({q.1.1, q.1.2, q.2} : Finset V) ∈ trG adj G := by
  have hn := cnT_ne h hG hq
  obtain ⟨⟨x, x'⟩, y⟩ := q
  simp only [cnT, mem_sigma, Gp, cn, mem_filter, mem_univ, true_and] at hq hn ⊢
  obtain ⟨g1, g2, g3, ha⟩ := hq
  have e : ({x, x', y} : Finset V) = {y, x, x'} := by ext; simp; tauto
  simp only [trG, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rw [e]
    rcases ha with ha | ha
    · exact h.tr_in ha.1 ha.2 hn.1
    · exact h.tr_out ha.1 ha.2 hn.1
  · have g1' := hs _ _ g1; have g2' := hs _ _ g2; have g3' := hs _ _ g3
    simp only [mem_insert, mem_singleton]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first | assumption | exact absurd rfl hab

/-- Each triple arises at most four times. -/
lemma cnT_fiber (h : IsTour adj) (hG : ∀ x, ¬ G x x) {T : Finset V} (hT : T ∈ trG adj G) :
    #{q ∈ cnT adj G | ({q.1.1, q.1.2, q.2} : Finset V) = T} ≤ 4 := by
  obtain ⟨u, v, w, a, b, c, rfl⟩ := (mem_filter.1 hT).2.1
  refine (card_le_card (t := {⟨(u, v), w⟩, ⟨(v, u), w⟩, ⟨(v, w), u⟩, ⟨(w, v), u⟩}) ?_).trans
    card_le_four
  intro q hq
  obtain ⟨hq, e⟩ := mem_filter.1 hq
  have hn := cnT_ne h hG hq
  obtain ⟨⟨x, x'⟩, y⟩ := q
  simp only [cnT, mem_sigma, Gp, cn, mem_filter, mem_univ, true_and] at hq hn e
  obtain ⟨-, -, -, ha⟩ := hq
  have hx : x ∈ ({u, v, w} : Finset V) := e ▸ by simp
  have hx' : x' ∈ ({u, v, w} : Finset V) := e ▸ by simp
  have hy : y ∈ ({u, v, w} : Finset V) := e ▸ by simp
  have a' := h.asymm a; have b' := h.asymm b
  clear e hT
  simp only [mem_insert, mem_singleton] at hx hx' hy
  rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> simp_all

lemma sum_cnT (h : IsTour adj) (hs : ∀ x y, G x y → G y x) (hG : ∀ x, ¬ G x x) :
    ∑ p ∈ Gp G, ∑ y ∈ cn adj G p.1 p.2, max 0 (zT z {p.1, p.2, y}) ≤
      4 * ∑ T ∈ trG adj G, max 0 (zT z T) := by
  have e := sum_sigma (Gp G) (fun p => cn adj G p.1 p.2)
    (fun q : Σ _ : V × V, V => max 0 (zT z {q.1.1, q.1.2, q.2}))
  refine e.symm.trans_le ?_
  change ∑ q ∈ cnT adj G, _ ≤ _
  rw [← sum_fiberwise_of_maps_to (t := trG adj G) fun q hq => cnT_mem h hs hG hq, mul_sum]
  refine sum_le_sum fun T hT => ?_
  rw [sum_congr rfl (g := fun _ => max 0 (zT z T)) fun q hq => by rw [(mem_filter.1 hq).2],
    sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnT_fiber h hG hT) (le_max_left _ _)

/-- One pair. -/
lemma CC_le (hK : 0 < K) (h : IsTour adj) (hG : ∀ x, ¬ G x x) (hz : ∀ x y, z x y = z y x)
    {p : V × V} (hp : p ∈ Gp G) : CC adj G z K p.1 p.2 ≤ max 0 (-z p.1 p.2) / 2 +
      K⁻¹ / 2 * ∑ y ∈ cn adj G p.1 p.2, max 0 (zT z {p.1, p.2, y}) := by
  have e : max 0 (-z p.1 p.2 / 2) = max 0 (-z p.1 p.2) / 2 := by
    rw [max_def, max_def]; split_ifs <;> linarith
  rw [CC, e, div_mul_eq_mul_div, mul_div_assoc, sum_div]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_)
    (inv_pos.2 hK).le)
  obtain ⟨h1, h2, h3⟩ := cnT_ne h hG (q := ⟨p, y⟩) (mem_sigma.2 ⟨hp, hy⟩)
  rw [zT_triple hz h1 h2 h3]
  have m1 := min_le_left (z p.1 y) (z p.2 y)
  have m2 := min_le_right (z p.1 y) (z p.2 y)
  set m := min (z p.1 y) (z p.2 y)
  have m3 := le_max_left 0 (z p.1 p.2 + z p.1 y + z p.2 y)
  have m4 := le_max_right 0 (z p.1 p.2 + z p.1 y + z p.2 y)
  rcases le_total m 0 with q | q
  · rw [max_eq_left q, max_eq_left ((min_le_left _ _).trans q)]; linarith
  · rw [max_eq_right q]
    rcases le_total m (-z p.1 p.2 / 2) with r | r
    · rw [min_eq_left r, max_eq_right q]; linarith
    · rw [min_eq_right r]; linarith [le_max_right 0 (-z p.1 p.2 / 2)]

/-- A symmetric sum over ordered pairs. -/
lemma sum_Gp_symm (h : IsTour adj) (hs : ∀ x y, G x y → G y x) (hG : ∀ x, ¬ G x x)
    (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ p ∈ Gp G, f p.1 p.2 = 2 * ∑ p ∈ arcsG adj G, f p.1 p.2 := by
  have e : ∑ p ∈ arcsG adj G, f p.1 p.2 = ∑ x, ∑ y, if adj x y ∧ G x y then f x y else 0 := by
    rw [arcsG, sum_filter, Fintype.sum_prod_type]
  have e' := e
  rw [sum_comm] at e'
  have e0 : ∑ p ∈ Gp G, f p.1 p.2 = ∑ x, ∑ y, if G x y then f x y else 0 := sum_pairs G f
  rw [two_mul]; nth_rw 1 [e]; rw [e', e0, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases g : G x y
  · have n : x ≠ y := fun e => hG _ (e ▸ g)
    rcases h.total n with a | a
    · simp [g, hs _ _ g, a, h.asymm a]
    · simp [g, hs _ _ g, a, h.asymm a, hf x y]
  · have g' : ¬ G y x := fun q => g (hs _ _ q)
    simp [g, g']

/-- "Negative arcs", integrated. -/
lemma sum_CC (hK : 0 < K) (h : IsTour adj) (hs : ∀ x y, G x y → G y x) (hG : ∀ x, ¬ G x x)
    (hz : ∀ x y, z x y = z y x) : ∑ p ∈ Gp G, CC adj G z K p.1 p.2 ≤
      ∑ p ∈ arcsG adj G, max 0 (-z p.1 p.2) + 2 / K * ∑ T ∈ trG adj G, max 0 (zT z T) := by
  refine (sum_le_sum fun p hp => CC_le hK h hG hz hp).trans ?_
  rw [sum_add_distrib, ← sum_div, ← mul_sum,
    sum_Gp_symm h hs hG (fun x y => max 0 (-z x y)) fun x y => by rw [hz]]
  have := mul_le_mul_of_nonneg_left (sum_cnT (z := z) h hs hG)
    (show 0 ≤ K⁻¹ / 2 by positivity)
  have e : K⁻¹ / 2 * (4 * ∑ T ∈ trG adj G, max 0 (zT z T)) =
    2 / K * ∑ T ∈ trG adj G, max 0 (zT z T) := by field_simp; ring
  linarith

/-- The upper bound `τ` for the error at level `μ`. -/
def tau (adj G : V → V → Prop) (K ζ L : ℝ) (a : V → ℝ) (z : V → V → ℝ) (μ : ℝ) : ℝ :=
  ∑ p ∈ Gp G, cc adj G z K p.1 p.2 μ +
    (-(1 - 4 * ζ) * (#{p ∈ arcsG adj G | μ < z p.1 p.2} : ℝ) +
    (2 * (4 + L) * K * (#{v ∈ (univ : Finset V) | μ < 2 * a v} : ℝ) +
      K⁻¹ * (#{T ∈ trG adj G | μ < zT z T} : ℝ)))

lemma Qp_lev (μ : ℝ) : Qp (lev adj G z μ) = {p ∈ arcsG adj G | μ < z p.1 p.2} := by
  ext p; simp only [Qp, arcsG, mem_filter, mem_univ, true_and]; simp only [lev, and_assoc]

lemma hh_eq (a : V → ℝ) (μ : ℝ) : hh a μ = 2 * (#{v ∈ (univ : Finset V) | μ < 2 * a v} : ℝ) := by
  have : ∀ v, μ / 2 < a v ↔ μ < 2 * a v := fun v => by constructor <;> intro <;> linarith
  simp only [hh, this]

/-- The integral of `τ`. -/
lemma hs_tau (ζ L : ℝ) (a : V → ℝ) : Hs (tau adj G K ζ L a z)
    (∑ p ∈ Gp G, CC adj G z K p.1 p.2 +
      (-(1 - 4 * ζ) * ∑ p ∈ arcsG adj G, max 0 (z p.1 p.2) +
      (2 * (4 + L) * K * ∑ v, max 0 (2 * a v) + K⁻¹ * ∑ T ∈ trG adj G, max 0 (zT z T)))) :=
  (Hs.sum _ fun _ _ => hs_cc _ _).add (((hs_card _ fun p : V × V => z p.1 p.2).mul _).add
    (((hs_card _ fun v => 2 * a v).mul _).add ((hs_card _ (zT z)).mul _)))

/-- The error at one level is at most `τ`. -/
lemma sigma_le {ζ k₀ L : ℝ} {a : V → ℝ} (h : IsTour adj) (hs : ∀ x y, G x y → G y x)
    (hG : ∀ x, ¬ G x x) (hK : 3 ≤ K) (hζ : 0 ≤ ζ) (hζ2 : ζ ≤ 1 / 2) (hk : 0 < k₀) (hkK : k₀ ≤ ζ * K)
    (hH : SparseH G ζ k₀) (hz : ∀ x y, z x y = z y x) (ha : ∀ x y, G x y → z x y ≤ a x + a y)
    (μ : ℝ) : s1 (lev adj G z μ) G K z μ + s2 (lev adj G z μ) G K + s3 (lev adj G z μ) G K +
      s4 (lev adj G z μ) K / 2 + K⁻¹ * (#{T ∈ trG adj G | μ < zT z T} : ℝ) + L * K * hh a μ +
      ζ * #(Qp (lev adj G z μ)) ≤ tau adj G K ζ L a z μ := by
  have hQ : ∀ x y, lev adj G z μ x y → adj x y ∧ G x y := fun x y q => ⟨q.1, q.2.1⟩
  have h1 := (oneLevel V adj G (lev adj G z μ) K {x | μ / 2 < a x} {x | μ / 2 < a x} h hs hG hQ hK
    fun x y q => by
      simp only [mem_filter, mem_univ, true_and]
      by_contra! hc
      linarith [ha x y q.2.1, q.2.2, hc.1, hc.2]).2
  have h2 := sHbound V adj G (lev adj G z μ) K ζ k₀ h hs hG hQ hK hζ hk hkK hH
  have h3 := s1_add (K := K) h hs hz μ
  have h4 : 0 ≤ s4 (lev adj G z μ) K := s4_nonneg
  have h5 := mul_le_mul_of_nonneg_right hζ2 h4
  have h6 : 4 * K * ((#{x | μ / 2 < a x} : ℝ) + #{x | μ / 2 < a x}) = 4 * K * hh a μ := by
    rw [hh]; ring
  rw [h6] at h1
  have h7 : 2 * (4 + L) * K * (#{v ∈ (univ : Finset V) | μ < 2 * a v} : ℝ) =
    4 * K * hh a μ + L * K * hh a μ := by rw [hh_eq]; ring
  rw [tau, h7, ← h3, ← Qp_lev]
  linarith

lemma s1_nonneg {Q : V → V → Prop} (μ : ℝ) : 0 ≤ s1 Q G K z μ :=
  sum_nonneg fun p _ => by
    split_ifs
    · exact sub_nonneg.2 (ww_le_one _ _)
    · exact sub_nonneg.2 (ww_le_div _ _)

/-- Comparison of three levels. -/
lemma good_level {τ N : ℝ → ℝ} {S R ε : ℝ} (hτ : Hs τ S) (hN : Hs N R) (hε : 0 < ε) (hR : 0 < R)
    (h0 : ∀ μ, 0 < μ → 0 ≤ τ μ) (hSR : S ≤ ε / 128 * R) (hN0 : ∀ μ, 0 ≤ N μ) :
    ∃ lam, 0 < lam ∧ 0 < N lam ∧ τ lam ≤ ε * N lam ∧ τ (1 / 16 * lam) ≤ ε * N lam ∧
      τ (1 / 4 * lam) ≤ ε * N lam := by
  by_contra! hc
  have h := (((hτ.add (hτ.scale (c := 1 / 16) (by norm_num))).add
    (hτ.scale (c := 1 / 4) (by norm_num))).add (hN.mul (-ε))).nonneg fun x hx => by
      have a1 := h0 x hx
      have a2 := h0 (1 / 16 * x) (by linarith)
      have a3 := h0 (1 / 4 * x) (by linarith)
      rcases (hN0 x).eq_or_lt with e | e
      · rw [← e]; linarith
      · by_contra! hh
        linarith [hc x hx e (by linarith) (by linarith)]
  norm_num at h
  nlinarith [mul_pos hε hR]

theorem twoLevel : TwoLevelStmt := by
  intro V _ adj G K ζ k₀ ε L a z h hs hG hK hζ hk hkK hH hε hε1 hζε hL ha0 hz ha hf
  have K0 : 0 < K := by linarith
  have Ki : 0 < K⁻¹ := inv_pos.2 K0
  set t := ∑ T ∈ trG adj G, max 0 (zT z T) with ht
  have t0 : 0 ≤ t := sum_nonneg fun _ _ => le_max_left _ _
  have a0 : 0 ≤ ∑ v, a v := sum_nonneg fun v _ => ha0 v
  set R := ∑ p ∈ arcsG adj G, max 0 (z p.1 p.2) with hR
  have hsplit : ∑ p ∈ arcsG adj G, z p.1 p.2 =
      R - ∑ p ∈ arcsG adj G, max 0 (-z p.1 p.2) := by
    rw [hR, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (z p.1 p.2) 0 with q | q
    · rw [max_eq_left q, max_eq_right (by linarith)]; ring
    · rw [max_eq_right q, max_eq_left (by linarith)]; ring
  have n0 : 0 ≤ ∑ p ∈ arcsG adj G, max 0 (-z p.1 p.2) := sum_nonneg fun _ _ => le_max_left _ _
  have R0 : 0 < R := by
    have : 0 ≤ 3 / K * t := by positivity
    have : 0 ≤ (16 + 4 * L) * K * ∑ v, a v := by positivity
    linarith
  have hS := sum_CC K0 h hs hG hz
  have hA : ∑ v, max 0 (2 * a v) = 2 * ∑ v, a v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => max_eq_right (by linarith [ha0 v])
  have hτ := hs_tau (adj := adj) (G := G) (K := K) (z := z) ζ L a
  have hσ := fun μ => sigma_le (L := L) h hs hG hK hζ (by linarith) hk hkK hH hz ha μ
  have e0 := fun μ => mul_nonneg Ki.le (Nat.cast_nonneg (α := ℝ) #{T ∈ trG adj G | μ < zT z T})
  have e1 := fun μ => s1_nonneg (Q := lev adj G z μ) (G := G) (K := K) (z := z) μ
  have e2 := fun μ => s2_nonneg (Q := lev adj G z μ) (G := G) (K := K)
  have e3 := fun μ => s3_nonneg (Q := lev adj G z μ) (G := G) K0
  have e4 := fun μ => s4_nonneg (Q := lev adj G z μ) (K := K)
  have e5 : ∀ μ, 0 ≤ L * K * hh a μ := fun μ => by unfold hh; positivity
  have e6 : ∀ μ, 0 ≤ ζ * (#(Qp (lev adj G z μ)) : ℝ) := fun μ => by positivity
  obtain ⟨lam, l0, p0, b1, b2, b3⟩ := good_level hτ
    (hs_card (arcsG adj G) fun p : V × V => z p.1 p.2) hε R0
    (fun μ _ => by linarith [hσ μ, e0 μ, e1 μ, e2 μ, e3 μ, e4 μ, e5 μ, e6 μ])
    (by
      rw [hA, ← hR, ← ht]
      have r1 : 3 / K * t = 2 / K * t + K⁻¹ * t := by field_simp; ring
      have r2 : ζ * R ≤ ε / 512 * R := mul_le_mul_of_nonneg_right (by linarith) R0.le
      linarith)
    fun μ => Nat.cast_nonneg _
  simp only [← Qp_lev] at p0 b1 b2 b3
  have c1 := hσ lam
  have c2 := hσ (1 / 16 * lam)
  have c3 := hσ (1 / 4 * lam)
  refine ⟨_, _, lam, lam, 1 / 16 * lam, l0, rfl, rfl, by linarith, le_rfl, by linarith,
    by linarith, by exact_mod_cast p0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [e0 lam, e1 lam, e2 lam, e3 lam, e4 lam, e5 lam, e6 lam]
  · linarith [e0 lam, e1 lam, e2 lam, e3 lam, e4 lam, e5 lam, e6 lam]
  · linarith [e0 lam, e1 lam, e2 lam, e3 lam, e4 lam, e5 lam, e6 lam]
  · linarith [e0 lam, e1 lam, e2 lam, e3 lam, e4 lam, e5 lam, e6 lam]
  all_goals try
    linarith [e0 (1 / 16 * lam), e1 (1 / 16 * lam), e2 (1 / 16 * lam), e3 (1 / 16 * lam),
      e4 (1 / 16 * lam), e5 (1 / 16 * lam), e6 (1 / 16 * lam)]
  have c4 : K⁻¹ * (#{T ∈ trG adj G | 1 / 4 * lam < zT z T} : ℝ) ≤
      ε * #(Qp (lev adj G z lam)) := by
    linarith [e1 (1 / 4 * lam), e2 (1 / 4 * lam), e3 (1 / 4 * lam),
      e4 (1 / 4 * lam), e5 (1 / 4 * lam), e6 (1 / 4 * lam)]
  rw [inv_mul_le_iff₀ K0] at c4
  rw [show lam / 4 = 1 / 4 * lam by ring]
  linarith


end LargeN
