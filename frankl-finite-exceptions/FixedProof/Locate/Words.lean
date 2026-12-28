module

public import FixedProof.Locate.Defs
public import FixedProof.LastTools.Indep

@[expose] public section

/-!
# Functions of words

`wordSq g = ‖P₁ g‖²` is the squared norm of the projection of `g` to the additive functions `a + Σ φ_p(ω_p)`. The fourth moment of an
additive function is bounded by the square of the second, so `‖P₁ g‖² ≤ C (𝔼 e)^{3/2}` for `|g| ≤ e ≤ 1` ((17.1) for words).
-/

open Finset
open scoped BigOperators

namespace Locate

/-! ## Means over a finite type -/

section mean
variable {Ω : Type*} [Fintype Ω]

lemma ex_cs (f g : Ω → ℝ) : (𝔼 ω, f ω * g ω) ^ 2 ≤ (𝔼 ω, f ω ^ 2) * 𝔼 ω, g ω ^ 2 := by
  simp only [expect_eq_sum_div_card]
  rw [div_pow, div_mul_div_comm, ← sq]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : 𝔼 ω, f ω ≤ 𝔼 ω, g ω := expect_le_expect fun ω _ => h ω

lemma ex_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ 𝔼 ω, f ω := expect_nonneg fun ω _ => h ω

lemma ex_add (f g : Ω → ℝ) : 𝔼 ω, (f ω + g ω) = 𝔼 ω, f ω + 𝔼 ω, g ω := expect_add_distrib _ _ _
lemma ex_sub (f g : Ω → ℝ) : 𝔼 ω, (f ω - g ω) = 𝔼 ω, f ω - 𝔼 ω, g ω := expect_sub_distrib _ _ _
lemma ex_mul (a : ℝ) (f : Ω → ℝ) : 𝔼 ω, a * f ω = a * 𝔼 ω, f ω := (mul_expect _ _ _).symm

lemma ex_le [Nonempty Ω] {f : Ω → ℝ} {a : ℝ} (h : ∀ ω, f ω ≤ a) : 𝔼 ω, f ω ≤ a := (ex_mono h).trans_eq (Fintype.expect_const a)

/-- Jensen for the square -/
lemma ex_sq_le [Nonempty Ω] (f : Ω → ℝ) : (𝔼 ω, f ω) ^ 2 ≤ 𝔼 ω, f ω ^ 2 := by
  have := ex_cs f fun _ => 1
  simpa using this

/-- Hölder with a fourth moment -/
lemma ex_holder {e g : Ω → ℝ} (he : ∀ ω, 0 ≤ e ω ∧ e ω ≤ 1) : (𝔼 ω, e ω * |g ω|) ^ 4 ≤ (𝔼 ω, e ω) ^ 3 * 𝔼 ω, g ω ^ 4 := by
  have h1 := ex_cs (fun ω => √(e ω)) fun ω => √(e ω) * |g ω|
  have h2 := ex_cs e fun ω => g ω ^ 2
  have e1 : ∀ ω, √(e ω) * (√(e ω) * |g ω|) = e ω * |g ω| := fun ω => by rw [← mul_assoc, Real.mul_self_sqrt (he ω).1]
  have e2 : ∀ ω, (√(e ω) * |g ω|) ^ 2 = e ω * g ω ^ 2 := fun ω => by rw [mul_pow, Real.sq_sqrt (he ω).1, sq_abs]
  simp only [e1, e2, Real.sq_sqrt (he _).1] at h1
  have h3 : 𝔼 ω, e ω ^ 2 ≤ 𝔼 ω, e ω := ex_mono fun ω => by nlinarith [(he ω).1, (he ω).2]
  have a0 : 0 ≤ 𝔼 ω, e ω := ex_nonneg fun ω => (he ω).1
  have m0 : 0 ≤ 𝔼 ω, g ω ^ 4 := ex_nonneg fun ω => by positivity
  have e4 : ∀ ω, (g ω ^ 2) ^ 2 = g ω ^ 4 := fun ω => by ring
  simp only [e4] at h2
  calc (𝔼 ω, e ω * |g ω|) ^ 4 = ((𝔼 ω, e ω * |g ω|) ^ 2) ^ 2 := by ring
    _ ≤ ((𝔼 ω, e ω) * 𝔼 ω, e ω * g ω ^ 2) ^ 2 := by gcongr
    _ = (𝔼 ω, e ω) ^ 2 * (𝔼 ω, e ω * g ω ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 ω, e ω) ^ 2 * ((𝔼 ω, e ω) * 𝔼 ω, g ω ^ 4) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

end mean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- exchanging a letter with an independent one -/
lemma ex_swap (p : ι) (H : (ι → Fin r) → Fin r → ℝ) :
    𝔼 ω : ι → Fin r, 𝔼 j, H (Function.update ω p j) (ω p) = 𝔼 ω, 𝔼 j, H ω j := by
  rw [← Finset.expect_product', ← Finset.expect_product', univ_product_univ]
  let e : ((ι → Fin r) × Fin r) ≃ ((ι → Fin r) × Fin r) :=
    { toFun := fun z => (Function.update z.1 p z.2, z.1 p)
      invFun := fun z => (Function.update z.1 p z.2, z.1 p)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  exact Fintype.expect_equiv e _ _ fun z => rfl

lemma ex_letter [NeZero r] (g : (ι → Fin r) → ℝ) (φ : Fin r → ℝ) (p : ι) : 𝔼 ω, g ω * φ (ω p) = 𝔼 j, φ j * letter g p j := by
  have h := ex_swap p fun ω (_ : Fin r) => g ω * φ (ω p)
  simp only [Function.update_self, Fintype.expect_const] at h
  rw [← h, expect_comm]
  refine expect_congr rfl fun j _ => ?_
  unfold letter; rw [mul_expect]
  exact expect_congr rfl fun ω _ => mul_comm _ _

lemma ex_letter_one [NeZero r] (g : (ι → Fin r) → ℝ) (p : ι) : 𝔼 j, letter g p j = 𝔼 ω, g ω := by
  have := ex_letter g (fun _ => 1) p
  simpa using this.symm

/-- independence of a letter and of a function that does not depend on it -/
lemma ex_indep [NeZero r] {F : (ι → Fin r) → ℝ} {p : ι} (hF : ∀ ω j, F (Function.update ω p j) = F ω) (φ : Fin r → ℝ) :
    𝔼 ω, F ω * φ (ω p) = (𝔼 ω, F ω) * 𝔼 j, φ j := by
  rw [ex_letter, mul_comm, expect_mul]
  exact expect_congr rfl fun j _ => by unfold letter; simp only [hF]

/-- an additive function -/
def aff (a : ℝ) (φ : ι → Fin r → ℝ) (s : Finset ι) (ω : ι → Fin r) : ℝ := a + ∑ p ∈ s, φ p (ω p)

lemma aff_update (a : ℝ) (φ : ι → Fin r → ℝ) {s : Finset ι} {p : ι} (hp : p ∉ s) (ω : ι → Fin r) (j : Fin r) :
    aff a φ s (Function.update ω p j) = aff a φ s ω := by
  unfold aff; congr 1
  exact sum_congr rfl fun q hq => by rw [Function.update_of_ne]; rintro rfl; exact hp hq

section
variable [NeZero r] {φ : ι → Fin r → ℝ} (h0 : ∀ p, 𝔼 j, φ p j = 0) (a : ℝ)
include h0

lemma ex_one_letter (f : Fin r → ℝ) (p : ι) : 𝔼 ω : ι → Fin r, f (ω p) = 𝔼 j, f j := by
  have := ex_indep (F := fun _ : ι → Fin r => 1) (p := p) (fun _ _ => rfl) f
  simpa using this

lemma aff_mean (s : Finset ι) : 𝔼 ω, aff a φ s ω = a := by
  unfold aff
  rw [ex_add, Fintype.expect_const, expect_sum_comm]
  rw [sum_eq_zero fun p _ => by rw [ex_one_letter h0 (φ p) p, h0], add_zero]

lemma aff_moments (hr : 3 ≤ r) (s : Finset ι) :
    𝔼 ω, aff a φ s ω ^ 2 = a ^ 2 + ∑ p ∈ s, 𝔼 j, φ p j ^ 2 ∧
      𝔼 ω, aff a φ s ω ^ 4 ≤ 3 * r * (a ^ 2 + ∑ p ∈ s, 𝔼 j, φ p j ^ 2) ^ 2 := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  induction s using Finset.induction_on with
  | empty =>
    simp only [aff, sum_empty, add_zero, Fintype.expect_const, true_and]
    nlinarith [sq_nonneg (a ^ 2)]
  | insert p s hp ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [sum_insert hp]
    set S := a ^ 2 + ∑ p ∈ s, 𝔼 j, φ p j ^ 2 with hS
    set v := 𝔼 j, φ p j ^ 2 with hv
    set W := aff a φ s
    have e : ∀ ω, aff a φ (insert p s) ω = W ω + φ p (ω p) := fun ω => by simp only [W, aff, sum_insert hp]; ring
    have up : ∀ ω j, W (Function.update ω p j) = W ω := fun ω j => aff_update a φ hp ω j
    have v0 : 0 ≤ v := ex_nonneg fun _ => sq_nonneg _
    have aS : a ^ 2 ≤ S := le_add_of_nonneg_right (sum_nonneg fun _ _ => ex_nonneg fun _ => sq_nonneg _)
    have k1 := ex_indep up (φ p)
    have k2 := ex_indep (F := fun ω => W ω ^ 2) (fun ω j => by rw [up]) fun j => φ p j ^ 2
    have k3 := ex_indep (F := fun ω => W ω ^ 3) (fun ω j => by rw [up]) (φ p)
    have k4 := ex_indep up fun j => φ p j ^ 3
    have m1 := aff_mean h0 a s
    have m4 : 𝔼 j, φ p j ^ 4 ≤ r * v ^ 2 := by
      rw [hv, expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_pow]
      have : ∑ j, φ p j ^ 4 ≤ (∑ j, φ p j ^ 2) ^ 2 := by
        rw [sq (∑ j, φ p j ^ 2), sum_mul]
        refine sum_le_sum fun j _ => ?_
        have h1 := single_le_sum (f := fun j => φ p j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (φ p j))
        calc φ p j ^ 4 = φ p j ^ 2 * φ p j ^ 2 := by ring
          _ ≤ _ := this
      calc _ ≤ (∑ j, φ p j ^ 2) ^ 2 / r := by gcongr
        _ = _ := by field_simp
    have m3 : 4 * (a * 𝔼 j, φ p j ^ 3) ≤ 2 * (a ^ 2 * v) + 2 * 𝔼 j, φ p j ^ 4 := by
      rw [hv, mul_expect, mul_expect, mul_expect, mul_expect, mul_expect, ← ex_add]
      exact ex_mono fun j => by nlinarith [sq_nonneg (a * φ p j - φ p j ^ 2)]
    rw [h0, mul_zero] at k1 k3
    rw [m1] at k4
    constructor
    · have : ∀ ω, aff a φ (insert p s) ω ^ 2 = W ω ^ 2 + 2 * (W ω * φ p (ω p)) + φ p (ω p) ^ 2 := fun ω => by rw [e]; ring
      simp only [this, ex_add, ex_mul, k1, i1, ex_one_letter h0 (fun j => φ p j ^ 2) p]; ring
    · have : ∀ ω, aff a φ (insert p s) ω ^ 4 =
          W ω ^ 4 + 4 * (W ω ^ 3 * φ p (ω p)) + 6 * (W ω ^ 2 * φ p (ω p) ^ 2) + 4 * (W ω * φ p (ω p) ^ 3) + φ p (ω p) ^ 4 :=
        fun ω => by rw [e]; ring
      simp only [this, ex_add, ex_mul, k2, k3, k4, i1, ex_one_letter h0 (fun j => φ p j ^ 4) p]
      rw [show a ^ 2 + (v + ∑ p ∈ s, 𝔼 j, φ p j ^ 2) = S + v by rw [hS]; ring]
      have S0 : 0 ≤ S := (sq_nonneg a).trans aS
      nlinarith [mul_nonneg S0 v0, mul_nonneg v0 (sub_nonneg.2 aS), mul_nonneg (sub_nonneg.2 hr3) (mul_nonneg S0 v0)]

end

/-! ## The projection -/

/-- `P₁ g` -/
noncomputable def proj (g : (ι → Fin r) → ℝ) (ω : ι → Fin r) : ℝ :=
  aff (𝔼 ω, g ω) (fun p j => letter g p j - 𝔼 ω, g ω) univ ω

variable [NeZero r]

lemma ex_mul_aff (g : (ι → Fin r) → ℝ) (a : ℝ) {φ : ι → Fin r → ℝ} (h0 : ∀ p, 𝔼 j, φ p j = 0) :
    𝔼 ω, g ω * aff a φ univ ω = a * 𝔼 ω, g ω + ∑ p, 𝔼 j, φ p j * (letter g p j - 𝔼 ω, g ω) := by
  have : ∀ ω, g ω * aff a φ univ ω = a * g ω + ∑ p, g ω * φ p (ω p) := fun ω => by unfold aff; rw [mul_add, mul_sum]; ring
  simp only [this, ex_add, ex_mul, expect_sum_comm, ex_letter]
  congr 1; refine sum_congr rfl fun p _ => ?_
  have : ∀ j, φ p j * (letter g p j - 𝔼 ω, g ω) = φ p j * letter g p j - (𝔼 ω, g ω) * φ p j := fun j => by ring
  simp only [this, ex_sub, ex_mul, h0]; ring

lemma letter_centred (g : (ι → Fin r) → ℝ) (p : ι) : 𝔼 j, (letter g p j - 𝔼 ω, g ω) = 0 := by
  rw [ex_sub, ex_letter_one, Fintype.expect_const, sub_self]

lemma ex_mul_proj (g : (ι → Fin r) → ℝ) : 𝔼 ω, g ω * proj g ω = wordSq g := by
  unfold proj; rw [ex_mul_aff _ _ (letter_centred g)]
  unfold wordSq; simp only [sq]

lemma ex_proj_sq (hr : 3 ≤ r) (g : (ι → Fin r) → ℝ) : 𝔼 ω, proj g ω ^ 2 = wordSq g :=
  (aff_moments (letter_centred g) _ hr univ).1

lemma ex_proj_four (hr : 3 ≤ r) (g : (ι → Fin r) → ℝ) : 𝔼 ω, proj g ω ^ 4 ≤ 3 * r * wordSq g ^ 2 :=
  (aff_moments (letter_centred g) _ hr univ).2

lemma wordSq_nonneg (g : (ι → Fin r) → ℝ) : 0 ≤ wordSq g :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => ex_nonneg fun _ => sq_nonneg _)

/-- `⟨g, ψ⟩² ≤ ‖P₁ g‖² ‖ψ‖²` for an additive `ψ` -/
lemma ex_mul_aff_sq (hr : 3 ≤ r) (g : (ι → Fin r) → ℝ) (a : ℝ) {φ : ι → Fin r → ℝ} (h0 : ∀ p, 𝔼 j, φ p j = 0) :
    (𝔼 ω, g ω * aff a φ univ ω) ^ 2 ≤ wordSq g * 𝔼 ω, aff a φ univ ω ^ 2 := by
  have h : 𝔼 ω, g ω * aff a φ univ ω = 𝔼 ω, proj g ω * aff a φ univ ω := by
    have e : ∀ ω, proj g ω * aff a φ univ ω = aff a φ univ ω * proj g ω := fun ω => mul_comm _ _
    simp only [e]
    unfold proj
    rw [ex_mul_aff _ _ (letter_centred g), ex_mul_aff _ _ h0, aff_mean h0]
    congr 1
    · ring
    · refine sum_congr rfl fun p _ => ?_
      have l : ∀ j, letter (aff a φ univ) p j = a + φ p j := fun j => by
        have hp : univ = insert p (univ.erase p) := (insert_erase (mem_univ p)).symm
        have : ∀ ω : ι → Fin r, aff a φ univ (Function.update ω p j) = aff a φ (univ.erase p) ω + φ p j := fun ω => by
          rw [← aff_update a φ (notMem_erase p univ) ω j]
          unfold aff; conv_lhs => rw [hp, sum_insert (notMem_erase _ _), Function.update_self]
          ring
        unfold letter; simp only [this]
        rw [ex_add, aff_mean h0, Fintype.expect_const]
      simp only [l, add_sub_cancel_left]
      exact expect_congr rfl fun j _ => mul_comm _ _
  rw [h, ← ex_proj_sq hr]; exact ex_cs _ _

lemma wordSq_le (hr : 3 ≤ r) (g : (ι → Fin r) → ℝ) : wordSq g ≤ 𝔼 ω, g ω ^ 2 := by
  have h := ex_cs g (proj g)
  rw [ex_mul_proj, ex_proj_sq hr] at h
  have g0 : 0 ≤ 𝔼 ω, g ω ^ 2 := ex_nonneg fun _ => sq_nonneg _
  rcases (wordSq_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0]; exact g0
  · nlinarith

/-- (17.1) for words -/
lemma wordSq_event (hr : 3 ≤ r) {e g : (ι → Fin r) → ℝ} (he : ∀ ω, 0 ≤ e ω ∧ e ω ≤ 1) (hg : ∀ ω, |g ω| ≤ e ω) :
    wordSq g ^ 2 ≤ 3 * r * (𝔼 ω, e ω) ^ 3 := by
  have h1 : wordSq g ≤ 𝔼 ω, e ω * |proj g ω| := by
    rw [← ex_mul_proj]
    exact ex_mono fun ω => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg ω) (abs_nonneg _))
  have h2 := ex_holder (g := proj g) he
  have w0 := wordSq_nonneg g
  have e0 : 0 ≤ 𝔼 ω, e ω := ex_nonneg fun ω => (he ω).1
  have h3 : wordSq g ^ 4 ≤ (𝔼 ω, e ω) ^ 3 * (3 * r * wordSq g ^ 2) :=
    (pow_le_pow_left₀ w0 h1 4).trans (h2.trans (by gcongr; exact ex_proj_four hr g))
  rcases w0.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · have : wordSq g ^ 2 * wordSq g ^ 2 ≤ 3 * r * (𝔼 ω, e ω) ^ 3 * wordSq g ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)

lemma letter_add (f g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : letter (fun ω => f ω + g ω) p j = letter f p j + letter g p j := by
  unfold letter; rw [← ex_add]

lemma wordSq_add_le (f g : (ι → Fin r) → ℝ) : wordSq (fun ω => f ω + g ω) ≤ 2 * wordSq f + 2 * wordSq g := by
  unfold wordSq
  simp only [letter_add]
  rw [ex_add f g]
  have h : ∑ p, 𝔼 j, (letter f p j + letter g p j - (𝔼 ω, f ω + 𝔼 ω, g ω)) ^ 2 ≤
      2 * ∑ p, 𝔼 j, (letter f p j - 𝔼 ω, f ω) ^ 2 + 2 * ∑ p, 𝔼 j, (letter g p j - 𝔼 ω, g ω) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← ex_mul, ← ex_mul]
    refine le_trans (ex_mono (Ω := Fin r) fun j => ?_) (ex_add _ _).le
    nlinarith [sq_nonneg (letter f p j - 𝔼 ω, f ω - (letter g p j - 𝔼 ω, g ω))]
  nlinarith [sq_nonneg (𝔼 ω, f ω - 𝔼 ω, g ω)]

end Locate
