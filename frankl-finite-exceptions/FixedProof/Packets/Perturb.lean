module

public import FixedProof.Packets.Tensor
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Perturbation of a product of kernels

`form K a b = Σ K x y a(x) b(y)`. If every factor `K p` has norm one on constants and norm `ρ < 1` on centred functions,
then a change of size `h` in every factor changes the product by `O(h)` only (`perturb`). The proof uses Schwarz's
lemma in a complex parameter instead of an expansion over supports.
-/

open Finset

namespace Packets

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `‖a‖` in `L²(μ)` -/
noncomputable def nrm (μ : X → ℝ) (a : X → ℂ) : ℝ := √(∑ x, μ x * ‖a x‖ ^ 2)

lemma nrm_nonneg (μ : X → ℝ) (a : X → ℂ) : 0 ≤ nrm μ a := Real.sqrt_nonneg _

lemma nrm_sq {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (a : X → ℂ) : nrm μ a ^ 2 = ∑ x, μ x * ‖a x‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _))

/-- the bilinear form of a kernel -/
def form (K : X → Y → ℂ) (a : X → ℂ) (b : Y → ℂ) : ℂ := ∑ x, ∑ y, K x y * a x * b y

/-- the mean -/
def cmu (μ : X → ℝ) (a : X → ℂ) : ℂ := ∑ x, (μ x : ℂ) * a x

lemma form_add_left (K : X → Y → ℂ) (a a' : X → ℂ) (b : Y → ℂ) :
    form K (fun x => a x + a' x) b = form K a b + form K a' b := by
  simp only [form, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_add_right (K : X → Y → ℂ) (a : X → ℂ) (b b' : Y → ℂ) :
    form K a (fun x => b x + b' x) = form K a b + form K a b' := by
  simp only [form, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_const_left (K : X → Y → ℂ) (m : ℂ) (b : Y → ℂ) :
    form K (fun _ => m) b = m * form K (fun _ => 1) b := by
  simp only [form, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_const_right (K : X → Y → ℂ) (a : X → ℂ) (m : ℂ) :
    form K a (fun _ => m) = m * form K a (fun _ => 1) := by
  simp only [form, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_add_smul (K D : X → Y → ℂ) (z : ℂ) (a : X → ℂ) (b : Y → ℂ) :
    form (fun x y => K x y + z * D x y) a b = form K a b + z * form D a b := by
  simp only [form, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The bounds of a kernel on constants and centred functions. -/
structure Block (μ : X → ℝ) (ν : Y → ℝ) (K : X → Y → ℂ) (one : ℂ) (ε ε' ρ : ℝ) : Prop where
  cc : form K (fun _ => 1) (fun _ => 1) = one
  cb : ∀ b, cmu ν b = 0 → ‖form K (fun _ => 1) b‖ ≤ ε * nrm ν b
  ac : ∀ a, cmu μ a = 0 → ‖form K a (fun _ => 1)‖ ≤ ε' * nrm μ a
  ab : ∀ a b, cmu μ a = 0 → cmu ν b = 0 → ‖form K a b‖ ≤ ρ * nrm μ a * nrm ν b

lemma Block.add_smul {μ : X → ℝ} {ν : Y → ℝ} {K D : X → Y → ℂ} {ε ε' ρ h : ℝ} (hK : Block μ ν K 1 ε ε' ρ)
    (hD : Block μ ν D 0 (ε * h) (ε' * h) h) (hh : 0 < h) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {c : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ c) :
    Block μ ν (fun x y => K x y + z / h * D x y) 1 (ε * (1 + c)) (ε' * (1 + c)) (ρ + c) := by
  have hz' : ‖z / h‖ * h = ‖z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]; field_simp
  have key : ∀ (a : X → ℂ) (b : Y → ℂ) {A B N : ℝ}, 0 ≤ N → 0 ≤ B → ‖form K a b‖ ≤ A * N →
      ‖form D a b‖ ≤ B * h * N → ‖form (fun x y => K x y + z / h * D x y) a b‖ ≤ (A + B * c) * N := by
    intro a b A B N hN hB h1 h2
    rw [form_add_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h3 : ‖z / h‖ * ‖form D a b‖ ≤ ‖z / h‖ * (B * h * N) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h4 : ‖z / h‖ * (B * h * N) = ‖z‖ * (B * N) := by rw [← hz']; ring
    have h5 : ‖z‖ * (B * N) ≤ c * (B * N) := mul_le_mul_of_nonneg_right hz (mul_nonneg hB hN)
    linarith
  constructor
  · rw [form_add_smul, hK.cc, hD.cc]; simp
  · intro b hb
    have := key _ b (nrm_nonneg ν b) hε (hK.cb b hb) (hD.cb b hb)
    rwa [show ε * (1 + c) = ε + ε * c by ring]
  · intro a ha
    have := key a _ (nrm_nonneg μ a) hε' (hK.ac a ha) (hD.ac a ha)
    rwa [show ε' * (1 + c) = ε' + ε' * c by ring]
  · intro a b ha hb
    have := key a b (A := ρ) (B := 1) (N := nrm μ a * nrm ν b)
      (mul_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _)) zero_le_one
      (by rw [← mul_assoc]; exact hK.ab a b ha hb) (by rw [one_mul, ← mul_assoc]; exact hD.ab a b ha hb)
    rw [one_mul] at this
    rwa [mul_assoc]

/-- splitting off the mean -/
lemma nrm_split {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (a : X → ℂ) :
    cmu μ (fun x => a x - cmu μ a) = 0 ∧
      nrm μ a ^ 2 = ‖cmu μ a‖ ^ 2 + nrm μ (fun x => a x - cmu μ a) ^ 2 := by
  have h1' : ∑ x, (μ x : ℂ) = 1 := by exact_mod_cast h1
  set m := cmu μ a with hm
  have e1 : cmu μ (fun x => a x - m) = 0 := by
    simp only [cmu, mul_sub, sum_sub_distrib, ← sum_mul, h1', one_mul]
    rw [hm]; simp [cmu]
  refine ⟨e1, ?_⟩
  rw [nrm_sq hμ, nrm_sq hμ]
  have e2 : ∀ x, μ x * ‖a x‖ ^ 2 = μ x * ‖a x - m‖ ^ 2 + μ x * ‖m‖ ^ 2 +
      2 * ((μ x : ℂ) * (a x - m) * (starRingEnd ℂ) m).re := by
    intro x
    have : ‖a x‖ ^ 2 = ‖(a x - m) + m‖ ^ 2 := by rw [sub_add_cancel]
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, mul_assoc, Complex.re_ofReal_mul]
    ring
  rw [sum_congr rfl fun x _ => e2 x, sum_add_distrib, sum_add_distrib, ← sum_mul, h1, ← mul_sum, ← Complex.re_sum,
    ← sum_mul]
  have : ∑ x, (μ x : ℂ) * (a x - m) = 0 := e1
  rw [this]; simp; ring

lemma two_by_two {m n α β ε ε' ρ κ : ℝ} (hρ : ρ < 1) (hρ0 : 0 ≤ ρ)
    (hκ : κ = (max ε ε') ^ 2 / (1 - ρ)) (hm : 0 ≤ m) (hn : 0 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    m * n + ε * m * β + ε' * n * α + ρ * α * β ≤ (1 + κ) * (√(m ^ 2 + α ^ 2) * √(n ^ 2 + β ^ 2)) := by
  set A := √(m ^ 2 + α ^ 2)
  set B := √(n ^ 2 + β ^ 2)
  have hA : A ^ 2 = m ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hB : B ^ 2 = n ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have h1 : 0 < 1 - ρ := by linarith
  set e := max ε ε' with he
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκe : κ * (1 - ρ) = e ^ 2 := by rw [hκ]; field_simp
  rcases hA0.eq_or_lt with h0 | hA1
  · have : m = 0 ∧ α = 0 := by rw [← h0] at hA; constructor <;> nlinarith [sq_nonneg m, sq_nonneg α]
    rw [this.1, this.2, ← h0]; simp
  rcases hB0.eq_or_lt with h0 | hB1
  · have : n = 0 ∧ β = 0 := by rw [← h0] at hB; constructor <;> nlinarith [sq_nonneg n, sq_nonneg β]
    rw [this.1, this.2, ← h0]; simp
  -- scale to `A = B = 1`
  have key : ∀ m n α β : ℝ, 0 ≤ m → 0 ≤ n → 0 ≤ α → 0 ≤ β → m ^ 2 + α ^ 2 = 1 → n ^ 2 + β ^ 2 = 1 →
      m * n + ε * m * β + ε' * n * α + ρ * α * β ≤ 1 + κ := by
    intro m n α β hm hn hα hβ h2 h3
    have i1 : ε * m * β ≤ e * m * β := by
      have := le_max_left ε ε'; have := mul_nonneg hm hβ; nlinarith
    have i2 : ε' * n * α ≤ e * n * α := by
      have := le_max_right ε ε'; have := mul_nonneg hn hα; nlinarith
    have i3 : 2 * (e * m * β) ≤ κ * m ^ 2 + (1 - ρ) * β ^ 2 := by
      have : 0 ≤ (e * m - (1 - ρ) * β) ^ 2 / (1 - ρ) := by positivity
      have e1 : (e * m - (1 - ρ) * β) ^ 2 / (1 - ρ) = κ * m ^ 2 + (1 - ρ) * β ^ 2 - 2 * (e * m * β) := by
        rw [hκ]; field_simp; ring
      linarith
    have i4 : 2 * (e * n * α) ≤ κ * n ^ 2 + (1 - ρ) * α ^ 2 := by
      have : 0 ≤ (e * n - (1 - ρ) * α) ^ 2 / (1 - ρ) := by positivity
      have e1 : (e * n - (1 - ρ) * α) ^ 2 / (1 - ρ) = κ * n ^ 2 + (1 - ρ) * α ^ 2 - 2 * (e * n * α) := by
        rw [hκ]; field_simp; ring
      linarith
    nlinarith [sq_nonneg (m - n), mul_nonneg hρ0 (sq_nonneg (α - β)), mul_nonneg hκ0 (sq_nonneg α),
      mul_nonneg hκ0 (sq_nonneg β)]
  have := key (m / A) (n / B) (α / A) (β / B) (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [div_pow, div_pow, ← add_div, ← hA]; field_simp) (by rw [div_pow, div_pow, ← add_div, ← hB]; field_simp)
  have e2 : m / A * (n / B) + ε * (m / A) * (β / B) + ε' * (n / B) * (α / A) + ρ * (α / A) * (β / B) =
      (m * n + ε * m * β + ε' * n * α + ρ * α * β) / (A * B) := by field_simp
  rw [e2, div_le_iff₀ (by positivity)] at this
  exact this

lemma Block.bound {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) {K : X → Y → ℂ} {ε ε' ρ : ℝ} (h : Block μ ν K 1 ε ε' ρ) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ)
    (a : X → ℂ) (b : Y → ℂ) :
    ‖form K a b‖ ≤ (1 + (max ε ε') ^ 2 / (1 - ρ)) * (nrm μ a * nrm ν b) := by
  obtain ⟨a1, a2⟩ := nrm_split hμ hμ1 a
  obtain ⟨b1, b2⟩ := nrm_split hν hν1 b
  set m := cmu μ a
  set n := cmu ν b
  set a' := fun x => a x - m with ha'
  set b' := fun x => b x - n with hb'
  have e1 : form K a b = m * n + m * form K (fun _ => 1) b' + n * form K a' (fun _ => 1) + form K a' b' := by
    have h1 : a = fun x => m + a' x := by funext x; simp [ha']
    have h2 : b = fun x => n + b' x := by funext x; simp [hb']
    conv_lhs => rw [h1, h2]
    rw [form_add_left, form_add_right, form_add_right, form_const_left, form_const_right, form_const_left K m b',
      form_const_right K a' n, h.cc]
    ring
  have h2 := two_by_two (ε := ε) (ε' := ε') hρ hρ0 rfl (norm_nonneg m) (norm_nonneg n) (nrm_nonneg μ a')
    (nrm_nonneg ν b')
  rw [← a2, ← b2, Real.sqrt_sq (nrm_nonneg _ _), Real.sqrt_sq (nrm_nonneg _ _)] at h2
  refine le_trans ?_ h2
  rw [e1]
  have i1 := h.cb b' b1
  have i2 := h.ac a' a1
  have i3 := h.ab a' b' a1 b1
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) ?_)) ?_)) i3)
  · rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left i1 (norm_nonneg m)]
  · rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left i2 (norm_nonneg n)]

/-- products of kernels on words -/
lemma form_prod_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → X → ℝ} {ν : ι → Y → ℝ}
    (hμ : ∀ p x, 0 ≤ μ p x) (hν : ∀ p y, 0 < ν p y) {K : ι → X → Y → ℂ} {c : ι → ℝ} (hc : ∀ p, 0 ≤ c p)
    (h : ∀ p a b, ‖form (K p) a b‖ ≤ c p * (nrm (μ p) a * nrm (ν p) b)) (α : (ι → X) → ℂ) (β : (ι → Y) → ℂ) :
    ‖form (fun (x : ι → X) (y : ι → Y) => ∏ p, K p (x p) (y p)) α β‖ ≤
      (∏ p, c p) * (nrm (fun x : ι → X => ∏ p, μ p (x p)) α * nrm (fun y : ι → Y => ∏ p, ν p (y p)) β) := by
  have hν0 : ∀ p y, 0 ≤ ν p y := fun p y => (hν p y).le
  have hne : ∀ p y, (ν p y : ℂ) ≠ 0 := fun p y => by exact_mod_cast (hν p y).ne'
  have h1 : ∀ p, Op (μ p) (ν p) (fun y x => K p x y / ν p y) (c p) := fun p => by
    refine Op.of_form (hc p) (hμ p) (hν0 p) fun a b => ?_
    have := h p a b
    rw [nrm, nrm, ← mul_assoc] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    rw [form, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    field_simp [hne p y]
  have h2 := Op.form (prod_nonneg fun p _ => hc p) (fun y : ι → Y => prod_nonneg fun p _ => hν0 p (y p))
    (Op.prod hμ hν0 h1) α β
  rw [nrm, nrm, ← mul_assoc]
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [form, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_div_distrib]
  push_cast
  have : (∏ p, (ν p (y p) : ℂ)) ≠ 0 := prod_ne_zero_iff.2 fun p _ => hne p _
  field_simp

/-- **Perturbation of a product.** -/
theorem perturb {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → X → ℝ} {ν : ι → Y → ℝ}
    (hμ : ∀ p x, 0 ≤ μ p x) (hμ1 : ∀ p, ∑ x, μ p x = 1) (hν : ∀ p y, 0 < ν p y) (hν1 : ∀ p, ∑ y, ν p y = 1)
    {K D : ι → X → Y → ℂ} {ε : ι → ℝ} {ρ h S : ℝ} (hε : ∀ p, 0 ≤ ε p) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hh : 0 < h)
    (hh1 : h < (1 - ρ) / 2) (hS : ∑ p, ε p ^ 2 ≤ S) (hK : ∀ p, Block (μ p) (ν p) (K p) 1 (ε p) (ε p) ρ)
    (hD : ∀ p, Block (μ p) (ν p) (D p) 0 (ε p * h) (ε p * h) h) (α : (ι → X) → ℂ) (β : (ι → Y) → ℂ) :
    ‖form (fun (x : ι → X) (y : ι → Y) => ∏ p, (K p (x p) (y p) + D p (x p) (y p))) α β -
        form (fun (x : ι → X) (y : ι → Y) => ∏ p, K p (x p) (y p)) α β‖ ≤
      8 / (1 - ρ) * Real.exp (8 * S / (1 - ρ)) * h *
        (nrm (fun x : ι → X => ∏ p, μ p (x p)) α * nrm (fun y : ι → Y => ∏ p, ν p (y p)) β) := by
  have h1 : 0 < 1 - ρ := by linarith
  set c := (1 - ρ) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  set N := nrm (fun x : ι → X => ∏ p, μ p (x p)) α * nrm (fun y : ι → Y => ∏ p, ν p (y p)) β with hN
  have hN0 : 0 ≤ N := mul_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _)
  set M := Real.exp (8 * S / (1 - ρ)) * N with hM
  have hM0 : 0 ≤ M := by positivity
  set f : ℂ → ℂ := fun z => form (fun (x : ι → X) (y : ι → Y) => ∏ p, (K p (x p) (y p) + z / h * D p (x p) (y p))) α β
    with hf
  have bd : ∀ z : ℂ, ‖z‖ ≤ c → ‖f z‖ ≤ M := by
    intro z hz
    have h2 : ∀ p, Block (μ p) (ν p) (fun x y => K p x y + z / h * D p x y) 1 (ε p * (1 + c)) (ε p * (1 + c))
        (ρ + c) := fun p => (hK p).add_smul (hD p) hh (hε p) (hε p) hz
    have h3 : ρ + c < 1 := by rw [hc]; linarith
    refine (form_prod_bound hμ hν (c := fun p => 1 + (max (ε p * (1 + c)) (ε p * (1 + c))) ^ 2 / (1 - (ρ + c)))
      (fun p => ?_) (fun p a b => (h2 p).bound (hμ p) (hμ1 p) (fun y => (hν p y).le) (hν1 p) h3 (by positivity) a b)
      α β).trans (mul_le_mul_of_nonneg_right ?_ hN0)
    · have : 0 < 1 - (ρ + c) := by linarith
      positivity
    · have h4 : ∀ p, 1 + (max (ε p * (1 + c)) (ε p * (1 + c))) ^ 2 / (1 - (ρ + c)) ≤
          Real.exp (8 / (1 - ρ) * ε p ^ 2) := by
        intro p
        rw [max_self, show 1 - (ρ + c) = (1 - ρ) / 2 by rw [hc]; ring]
        have : (ε p * (1 + c)) ^ 2 / ((1 - ρ) / 2) ≤ 8 / (1 - ρ) * ε p ^ 2 := by
          rw [show 8 / (1 - ρ) * ε p ^ 2 = 4 * ε p ^ 2 / ((1 - ρ) / 2) by field_simp; ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [mul_pow]
          nlinarith [sq_nonneg (ε p), mul_nonneg (sq_nonneg (ε p)) (by nlinarith : (0:ℝ) ≤ 4 - (1 + c) ^ 2)]
        linarith [Real.add_one_le_exp (8 / (1 - ρ) * ε p ^ 2)]
      have h5 : 0 < 1 - (ρ + c) := by linarith
      refine le_trans (Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => h4 p) ?_
      rw [← Real.exp_sum, ← mul_sum]
      refine Real.exp_le_exp.2 ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hdiff : Differentiable ℂ f := by
    intro z
    simp only [hf, form]
    fun_prop
  have e0 : f 0 = form (fun (x : ι → X) (y : ι → Y) => ∏ p, K p (x p) (y p)) α β := by simp [hf]
  have e1 : f h = form (fun (x : ι → X) (y : ι → Y) => ∏ p, (K p (x p) (y p) + D p (x p) (y p))) α β := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp [hf, div_self this]
  rw [← e0, ← e1]
  have goal_eq : 8 / (1 - ρ) * Real.exp (8 * S / (1 - ρ)) * h * N = 4 * M / c * h := by
    rw [hM, hc]; field_simp; ring
  rw [goal_eq]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := f) (c := 0) (z := h) (R₁ := c)
    (R₂ := 2 * M) hdiff.differentiableOn ?_ ?_
  · rw [dist_eq_norm, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hh.le] at this
    refine this.trans ?_
    gcongr; norm_num
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f z) (f 0), bd z hz.le, bd 0 (by simpa using hc0.le)]
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hh.le]; exact hh1

end Packets
