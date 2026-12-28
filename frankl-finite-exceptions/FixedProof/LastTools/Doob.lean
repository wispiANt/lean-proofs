module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Doob's maximal inequality in `L^p` for finite weighted spaces (Lemma 18)

`Ω` is finite with weights `μ ≥ 0`. A filtration is a decreasing sequence `s i` of equivalence relations (`s i` identifies
the points that cannot be told apart at time `i`).
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace LastTools

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- The maximum of `Y 0 ω, …, Y N ω`. -/
noncomputable def runMax (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun i => Y i ω

/-- `Y 0, …, Y N` is a submartingale: `Y i` is constant on the classes of `s i`, and on each class of `s i` the mean of
`Y (i+1)` is at least that of `Y i`. -/
structure IsSubmart (μ : Ω → ℝ) (s : ℕ → Setoid Ω) (Y : ℕ → Ω → ℝ) (N : ℕ) : Prop where
  anti : ∀ i j, i ≤ j → j ≤ N → s j ≤ s i
  adapted : ∀ i ≤ N, ∀ ω ω', s i ω ω' → Y i ω = Y i ω'
  le : ∀ i < N, ∀ ω₀, ∑ ω with s i ω ω₀, μ ω * Y i ω ≤ ∑ ω with s i ω ω₀, μ ω * Y (i + 1) ω

lemma le_runMax (Y : ℕ → Ω → ℝ) {i N : ℕ} (h : i ≤ N) (ω : Ω) : Y i ω ≤ runMax Y N ω :=
  le_sup' (fun i => Y i ω) (mem_range.2 (by omega))

lemma runMax_le {Y : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} {a : ℝ} (h : ∀ i ≤ N, Y i ω ≤ a) :
    runMax Y N ω ≤ a :=
  sup'_le _ _ fun i hi => h i (by have := mem_range.1 hi; omega)

lemma runMax_zero (Y : ℕ → Ω → ℝ) (ω : Ω) : runMax Y 0 ω = Y 0 ω :=
  le_antisymm (runMax_le fun i hi => by rw [Nat.le_zero.1 hi]) (le_runMax Y le_rfl ω)

lemma runMax_succ (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    runMax Y (N + 1) ω = max (runMax Y N ω) (Y (N + 1) ω) := by
  refine le_antisymm (runMax_le fun i hi => ?_) (max_le (runMax_le fun i hi =>
    le_runMax Y (by omega) ω) (le_runMax Y le_rfl ω))
  rcases Nat.lt_or_ge N i with h | h
  · rw [show i = N + 1 by omega]; exact le_max_right _ _
  · exact (le_runMax Y h ω).trans (le_max_left _ _)

/-- Summing over the classes of an equivalence relation. -/
lemma sum_classes (r : Setoid Ω) (F : Ω → ℝ) :
    ∑ ω, F ω = ∑ q : Quotient r, ∑ ω with r ω q.out, F ω := by
  rw [← sum_fiberwise univ (fun ω => (⟦ω⟧ : Quotient r)) F]
  refine sum_congr rfl fun q _ => sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact Quotient.exact (h.trans q.out_eq.symm)
  · intro h; exact (Quotient.sound h).trans q.out_eq

lemma IsSubmart.sum_mul_nonneg {μ : Ω → ℝ} {s : ℕ → Setoid Ω} {Y : ℕ → Ω → ℝ} {N : ℕ}
    (h : IsSubmart μ s Y N) {i : ℕ} (hi : i < N) {H : Ω → ℝ} (h0 : ∀ ω, 0 ≤ H ω)
    (hH : ∀ ω ω', s i ω ω' → H ω = H ω') :
    0 ≤ ∑ ω, μ ω * (H ω * (Y (i + 1) ω - Y i ω)) := by
  rw [sum_classes (s i)]
  refine sum_nonneg fun q _ => ?_
  have : ∑ ω with s i ω q.out, μ ω * (H ω * (Y (i + 1) ω - Y i ω)) =
      H q.out * (∑ ω with s i ω q.out, μ ω * Y (i + 1) ω -
        ∑ ω with s i ω q.out, μ ω * Y i ω) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    rw [hH ω q.out (mem_filter.1 hω).2]; ring
  rw [this]
  exact mul_nonneg (h0 _) (sub_nonneg.2 (h.le i hi _))

/-- Pathwise form of Doob's inequality. -/
lemma pathwise {p : ℝ} (hp : 1 < p) (Y : ℕ → Ω → ℝ) (ω : Ω) (N : ℕ) (h0 : ∀ i ≤ N, 0 ≤ Y i ω) :
    ∑ i ∈ range N, runMax Y i ω ^ (p - 1) * (Y (i + 1) ω - Y i ω) +
      (p - 1) / p * runMax Y N ω ^ p ≤ runMax Y N ω ^ (p - 1) * Y N ω := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ p = x ^ (p - 1) * x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [Real.zero_rpow hp0.ne', mul_zero]
    · conv_rhs => rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, runMax_zero]
    rw [hpow _ (h0 0 le_rfl)]
    have h1 : (p - 1) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
    have h2 := mul_nonneg (Real.rpow_nonneg (h0 0 le_rfl) (p - 1)) (h0 0 le_rfl)
    nlinarith
  | succ N ih =>
    have ih := ih fun i hi => h0 i (by omega)
    rw [sum_range_succ]
    set A := runMax Y N ω with hA
    have hA0 : 0 ≤ A := (h0 0 (by omega)).trans (le_runMax Y (Nat.zero_le _) ω)
    have hY : 0 ≤ Y (N + 1) ω := h0 _ le_rfl
    rcases le_total (Y (N + 1) ω) A with h | h
    · rw [runMax_succ, ← hA, max_eq_left h]
      linarith
    · rw [runMax_succ, ← hA, max_eq_right h]
      set B := Y (N + 1) ω
      have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hA0 (p - 1)) hY
        (Real.HolderConjugate.conjExponent hp).symm
      have he : (A ^ (p - 1)) ^ p.conjExponent = A ^ p := by
        rw [← Real.rpow_mul hA0, Real.conjExponent]
        congr 1
        field_simp [(by linarith : p - 1 ≠ 0)]
      rw [he] at hy
      have hc : A ^ p / p.conjExponent = (p - 1) / p * A ^ p := by
        rw [Real.conjExponent]; field_simp
      rw [hc] at hy
      have h3 : B ^ p / p = B ^ p - (p - 1) / p * B ^ p := by field_simp; ring
      rw [h3] at hy
      have := hpow B hY
      nlinarith

/-- **Lemma 18 (a)**, Doob's `L^p` maximal inequality, `p`-th powers. -/
theorem doob {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {s : ℕ → Setoid Ω} {Y : ℕ → Ω → ℝ} {N : ℕ}
    (h : IsSubmart μ s Y N) (h0 : ∀ i ≤ N, ∀ ω, 0 ≤ Y i ω) {p : ℝ} (hp : 1 < p) :
    ∑ ω, μ ω * runMax Y N ω ^ p ≤ (p / (p - 1)) ^ p * ∑ ω, μ ω * Y N ω ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hM0 : ∀ i ≤ N, ∀ ω, 0 ≤ runMax Y i ω := fun i hi ω =>
    (h0 0 (by omega) ω).trans (le_runMax Y (Nat.zero_le _) ω)
  -- the transform has nonnegative mean
  have h1 : 0 ≤ ∑ ω, μ ω * ∑ i ∈ range N, runMax Y i ω ^ (p - 1) * (Y (i + 1) ω - Y i ω) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonneg fun i hi => h.sum_mul_nonneg (mem_range.1 hi)
      (fun ω => Real.rpow_nonneg (hM0 i (mem_range.1 hi).le ω) _) fun ω ω' hω => ?_
    have : runMax Y i ω = runMax Y i ω' := by
      refine sup'_congr _ rfl fun j hj => ?_
      have hj := mem_range.1 hj
      have hi := mem_range.1 hi
      exact h.adapted j (by omega) _ _ (h.anti j i (by omega) hi.le hω)
    rw [this]
  set I := ∑ ω, μ ω * runMax Y N ω ^ p with hI
  set J := ∑ ω, μ ω * Y N ω ^ p with hJ
  have hI0 : 0 ≤ I := sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Real.rpow_nonneg (hM0 N le_rfl ω) _)
  have hJ0 : 0 ≤ J := sum_nonneg fun ω _ => mul_nonneg (hμ ω) (Real.rpow_nonneg (h0 N le_rfl ω) _)
  have h2 : (p - 1) / p * I ≤ ∑ ω, μ ω * (runMax Y N ω ^ (p - 1) * Y N ω) := by
    have : ∑ ω, μ ω * (∑ i ∈ range N, runMax Y i ω ^ (p - 1) * (Y (i + 1) ω - Y i ω) +
        (p - 1) / p * runMax Y N ω ^ p) ≤ ∑ ω, μ ω * (runMax Y N ω ^ (p - 1) * Y N ω) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (pathwise hp Y ω N fun i hi => h0 i hi ω) (hμ ω)
    simp only [mul_add, sum_add_distrib] at this
    have h3 : ∑ ω, μ ω * ((p - 1) / p * runMax Y N ω ^ p) = (p - 1) / p * I := by
      rw [hI, mul_sum]; exact sum_congr rfl fun ω _ => by ring
    linarith
  -- Hölder
  have hc : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < p.conjExponent := hc.symm.pos
  have h3 : ∑ ω, μ ω * (runMax Y N ω ^ (p - 1) * Y N ω) ≤
      J ^ (1 / p) * I ^ (1 / p.conjExponent) := by
    have := Real.inner_le_Lp_mul_Lq_of_nonneg univ hc
      (f := fun ω => μ ω ^ (1 / p) * Y N ω)
      (g := fun ω => μ ω ^ (1 / p.conjExponent) * runMax Y N ω ^ (p - 1))
      (fun ω _ => mul_nonneg (Real.rpow_nonneg (hμ ω) _) (h0 N le_rfl ω))
      (fun ω _ => mul_nonneg (Real.rpow_nonneg (hμ ω) _) (Real.rpow_nonneg (hM0 N le_rfl ω) _))
    refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (this.trans (le_of_eq ?_))
    · have : μ ω = μ ω ^ (1 / p) * μ ω ^ (1 / p.conjExponent) := by
        rw [← Real.rpow_add_of_nonneg (hμ ω) (by positivity) (by positivity), one_div, one_div,
          hc.inv_add_inv_eq_one, Real.rpow_one]
      nth_rewrite 1 [this]
      ring
    · congr 2
      · refine sum_congr rfl fun ω _ => ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hμ ω) _) (h0 N le_rfl ω), ← Real.rpow_mul (hμ ω),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      · refine sum_congr rfl fun ω _ => ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (hμ ω) _) (Real.rpow_nonneg (hM0 N le_rfl ω) _),
          ← Real.rpow_mul (hμ ω), one_div_mul_cancel hq0.ne', Real.rpow_one,
          ← Real.rpow_mul (hM0 N le_rfl ω)]
        congr 2
        rw [Real.conjExponent]; field_simp
  rcases hI0.eq_or_lt with h4 | h4
  · rw [← h4]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hJ0
  have h5 : (p - 1) / p * I ^ (1 / p) ≤ J ^ (1 / p) := by
    have h6 : I = I ^ (1 / p) * I ^ (1 / p.conjExponent) := by
      rw [← Real.rpow_add h4, one_div, one_div, hc.inv_add_inv_eq_one, Real.rpow_one]
    have h7 : 0 < I ^ (1 / p.conjExponent) := Real.rpow_pos_of_pos h4 _
    refine le_of_mul_le_mul_right ?_ h7
    rw [mul_assoc, ← h6]
    exact h2.trans h3
  have h8 : I ^ (1 / p) ≤ p / (p - 1) * J ^ (1 / p) := by
    have : I ^ (1 / p) = p / (p - 1) * ((p - 1) / p * I ^ (1 / p)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  calc I = (I ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hI0, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ (p / (p - 1) * J ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) h8 hp0.le
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ0 _), ← Real.rpow_mul hJ0,
          one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- The conditional mean of `g` given the class of `r`: the `μ`-mean over the class (`0` on classes of weight `0`). -/
noncomputable def cavg (μ : Ω → ℝ) (r : Setoid Ω) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω' with r ω' ω, μ ω' * g ω') / ∑ ω' with r ω' ω, μ ω'

lemma class_eq (r : Setoid Ω) {ω ω' : Ω} (h : r ω ω') :
    (univ.filter fun x => r x ω) = univ.filter fun x => r x ω' := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hx => r.trans' hx h, fun hx => r.trans' hx (r.symm' h)⟩

lemma cavg_congr (μ : Ω → ℝ) (r : Setoid Ω) (g : Ω → ℝ) {ω ω' : Ω} (h : r ω ω') :
    cavg μ r g ω = cavg μ r g ω' := by rw [cavg, cavg, class_eq r h]

lemma cavg_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (r : Setoid Ω) {g g' : Ω → ℝ} (h : ∀ ω, g ω ≤ g' ω)
    (ω : Ω) : cavg μ r g ω ≤ cavg μ r g' ω :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x))
    (sum_nonneg fun x _ => hμ x)

lemma cavg_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (r : Setoid Ω) {g : Ω → ℝ} (h : ∀ ω, 0 ≤ g ω)
    (ω : Ω) : 0 ≤ cavg μ r g ω :=
  div_nonneg (sum_nonneg fun x _ => mul_nonneg (hμ x) (h x)) (sum_nonneg fun x _ => hμ x)

lemma abs_cavg_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (r : Setoid Ω) (g : Ω → ℝ) (ω : Ω) :
    |cavg μ r g ω| ≤ cavg μ r (fun x => |g x|) ω := by
  rw [cavg, abs_div, abs_of_nonneg (sum_nonneg fun x _ => hμ x)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
    (sum_nonneg fun x _ => hμ x)
  exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hμ x)]

/-- Tower property. -/
lemma sum_cavg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {r r' : Setoid Ω} (h : r' ≤ r) (g : Ω → ℝ) (ω₀ : Ω) :
    ∑ ω with r ω ω₀, μ ω * cavg μ r' g ω = ∑ ω with r ω ω₀, μ ω * g ω := by
  rw [sum_filter, sum_filter, sum_classes r', sum_classes r']
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : r q.out ω₀
  · have h1 : ∀ ω ∈ univ.filter (fun ω => r' ω q.out), r ω ω₀ := fun ω hω =>
      r.trans' (h (mem_filter.1 hω).2) hq
    rw [sum_congr rfl fun ω hω => ite_eq_left (h1 ω hω), sum_congr rfl fun ω hω =>
      ite_eq_left (h1 ω hω), sum_congr rfl fun ω hω => by
        rw [cavg_congr μ r' g (mem_filter.1 hω).2], ← sum_mul, cavg]
    rcases eq_or_ne (∑ ω with r' ω q.out, μ ω) 0 with h0 | h0
    · rw [h0, zero_mul]
      rw [sum_eq_zero_iff_of_nonneg fun x _ => hμ x] at h0
      exact (sum_eq_zero fun x hx => by rw [h0 x hx, zero_mul]).symm
    · rw [mul_div_cancel₀ _ h0]
  · have h1 : ∀ ω ∈ univ.filter (fun ω => r' ω q.out), ¬ r ω ω₀ := fun ω hω h2 =>
      hq (r.trans' (r.symm' (h (mem_filter.1 hω).2)) h2)
    rw [sum_congr rfl fun ω hω => ite_eq_right (h1 ω hω), sum_congr rfl fun ω hω =>
      ite_eq_right (h1 ω hω)]

/-- Doob's inequality for the conditional means of one function `g ≥ 0`. -/
theorem doob_cavg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {s : ℕ → Setoid Ω} (hs : Antitone s) {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (N : ℕ) {p : ℝ} (hp : 1 < p) :
    ∑ ω, μ ω * runMax (fun i => cavg μ (s i) g) N ω ^ p ≤ (p / (p - 1)) ^ p * ∑ ω, μ ω * g ω ^ p := by
  set s' : ℕ → Setoid Ω := fun i => if i ≤ N then s i else ⊥ with hs'
  set Y : ℕ → Ω → ℝ := fun i => cavg μ (s' i) g with hY
  have hs1 : ∀ i j, i ≤ j → s' j ≤ s' i := by
    intro i j hij
    by_cases hj : j ≤ N
    · simp only [hs', hj, hij.trans hj, ite_true]; exact hs hij
    · simp only [hs', hj, ite_false]; exact bot_le
  have hsub : IsSubmart μ s' Y (N + 1) := by
    refine ⟨fun i j h _ => hs1 i j h, fun i _ ω ω' h => cavg_congr μ _ g h, fun i _ ω₀ => ?_⟩
    rw [sum_cavg hμ le_rfl, sum_cavg hμ (hs1 i (i + 1) (by omega))]
  have h1 := doob hμ hsub (fun i _ ω => cavg_nonneg hμ _ hg ω) hp
  have h2 : ∀ ω, μ ω * Y (N + 1) ω ^ p = μ ω * g ω ^ p := by
    intro ω
    rcases eq_or_ne (μ ω) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · have : s' (N + 1) = ⊥ := by simp [hs']
      have hf : (univ.filter fun x => s' (N + 1) x ω) = {ω} := by
        rw [this]; ext x; simp
      simp only [hY, cavg]
      rw [hf, sum_singleton, sum_singleton]
      rw [mul_div_cancel_left₀ _ h]
  rw [sum_congr rfl fun ω _ => h2 ω] at h1
  refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)) h1
  refine Real.rpow_le_rpow ((cavg_nonneg hμ (s 0) hg ω).trans
    (le_runMax (fun i => cavg μ (s i) g) (Nat.zero_le N) ω)) (runMax_le fun i hi => ?_) (by linarith)
  have : cavg μ (s i) g ω = Y i ω := by simp only [hY, hs', hi, ite_true]
  rw [this]
  exact le_runMax Y (by omega) ω

/-- **Lemma 18 (b).** Two independent filtrations, written on a product space. -/
theorem doob_two {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) {s : ℕ → Setoid Ω}
    {t : ℕ → Setoid Ω'} (hs : Antitone s) (ht : Antitone t) (g : Ω × Ω' → ℝ) (N L : ℕ) :
    ∑ ω : Ω × Ω', μ ω.1 * ν ω.2 *
        ((range (N + 1) ×ˢ range (L + 1)).sup' (nonempty_range_add_one.product nonempty_range_add_one)
          fun i => |cavg (fun x : Ω × Ω' => μ x.1 * ν x.2) ((s i.1).prod (t i.2)) g ω|) ^ 2 ≤
      16 * ∑ ω : Ω × Ω', μ ω.1 * ν ω.2 * g ω ^ 2 := by
  set u : Ω → Ω' → ℝ := fun a => runMax (fun l => cavg ν (t l) fun b => |g (a, b)|) L with hu
  have hu0 : ∀ a b, 0 ≤ u a b := fun a b =>
    (cavg_nonneg hν (t 0) (fun _ => abs_nonneg _) b).trans
      (le_runMax (fun l => cavg ν (t l) fun b => |g (a, b)|) (Nat.zero_le L) b)
  set v : Ω' → Ω → ℝ := fun b => runMax (fun i => cavg μ (s i) fun a => u a b) N with hv
  have hv0 : ∀ a b, 0 ≤ v b a := fun a b =>
    (cavg_nonneg hμ (s 0) (fun a => hu0 a b) a).trans
      (le_runMax (fun i => cavg μ (s i) fun a => u a b) (Nat.zero_le N) a)
  have key : ∀ (i l : ℕ), i ≤ N → l ≤ L → ∀ a b,
      |cavg (fun x : Ω × Ω' => μ x.1 * ν x.2) ((s i).prod (t l)) g (a, b)| ≤ v b a := by
    intro i l hi hl a b
    refine (abs_cavg_le (fun x => mul_nonneg (hμ _) (hν _)) _ _ _).trans ?_
    have hf : (univ.filter fun x : Ω × Ω' => (s i).prod (t l) x (a, b)) =
        (univ.filter fun x => s i x a) ×ˢ (univ.filter fun y => t l y b) := by
      ext ⟨x, y⟩; simp [Setoid.prod_apply]
    have h1 : cavg (fun x : Ω × Ω' => μ x.1 * ν x.2) ((s i).prod (t l)) (fun x => |g x|) (a, b) =
        cavg μ (s i) (fun a' => cavg ν (t l) (fun b' => |g (a', b')|) b) a := by
      simp only [cavg]
      rw [hf, sum_product, sum_product]
      simp only [mul_assoc, ← mul_sum, ← mul_div_assoc, ← sum_div]
      rw [← sum_mul, div_div, mul_comm (∑ ω' with t l ω' b, ν ω')]
    rw [h1]
    refine (cavg_mono hμ _ (fun a' => ?_) a).trans
      (le_runMax (fun i => cavg μ (s i) fun a => u a b) hi a)
    exact le_runMax (fun l => cavg ν (t l) fun b => |g (a', b)|) hl b
  have hd1 : ∀ b, ∑ a, μ a * v b a ^ 2 ≤ 4 * ∑ a, μ a * u a b ^ 2 := by
    intro b
    have := doob_cavg hμ hs (fun a => hu0 a b) N (p := 2) (by norm_num)
    norm_num at this
    exact this
  have hd2 : ∀ a, ∑ b, ν b * u a b ^ 2 ≤ 4 * ∑ b, ν b * g (a, b) ^ 2 := by
    intro a
    have := doob_cavg hν ht (fun b => abs_nonneg (g (a, b))) L (p := 2) (by norm_num)
    norm_num at this
    exact this
  calc _ ≤ ∑ ω : Ω × Ω', μ ω.1 * ν ω.2 * v ω.2 ω.1 ^ 2 := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ _) (hν _))
        have h0 : (0, 0) ∈ range (N + 1) ×ˢ range (L + 1) := by simp
        refine pow_le_pow_left₀ ((abs_nonneg _).trans (le_sup' (fun i : ℕ × ℕ =>
          |cavg (fun x : Ω × Ω' => μ x.1 * ν x.2) ((s i.1).prod (t i.2)) g ω|) h0))
          (sup'_le _ _ fun i hi => ?_) 2
        obtain ⟨h1, h2⟩ := mem_product.1 hi
        have h1 := mem_range.1 h1
        have h2 := mem_range.1 h2
        exact key i.1 i.2 (by omega) (by omega) ω.1 ω.2
    _ = ∑ b, ν b * ∑ a, μ a * v b a ^ 2 := by
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ ∑ b, ν b * (4 * ∑ a, μ a * u a b ^ 2) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hd1 b) (hν b)
    _ = 4 * ∑ a, μ a * ∑ b, ν b * u a b ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ ≤ 4 * ∑ a, μ a * (4 * ∑ b, ν b * g (a, b) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hd2 a) (hμ a)) (by norm_num)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end LastTools
