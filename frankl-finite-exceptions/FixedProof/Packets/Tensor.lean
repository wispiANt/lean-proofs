module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Products of kernels on finite weighted spaces

`Op μ ν L c`: the kernel `L` maps `L²(μ)` to `L²(ν)` with norm at most `c`. Products of kernels have norm at most the
product of the norms (`Op.prod`).
-/

open Finset

namespace Packets

/-- `a ↦ (y ↦ Σ_x L y x a(x))` has norm at most `c` from `L²(μ)` to `L²(ν)`. -/
def Op {X Y : Type*} [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ) (L : Y → X → ℂ) (c : ℝ) : Prop :=
  ∀ a : X → ℂ, ∑ y, ν y * ‖∑ x, L y x * a x‖ ^ 2 ≤ c ^ 2 * ∑ x, μ x * ‖a x‖ ^ 2

lemma sum_option_fun {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq (Option ι)] {X : Type*} [Fintype X] {M : Type*} [AddCommMonoid M]
    (f : (Option ι → X) → M) :
    ∑ x, f x = ∑ x0 : X, ∑ x' : ι → X, f (fun o => o.elim x0 x') := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ => X)) _ _ fun x => ?_
  congr 1
  funext o
  cases o <;> rfl

/-- the statement of `Op.prod` for one index type -/
def ProdStmt (X Y : Type*) [Fintype X] [Fintype Y] (ι : Type*) [Fintype ι] : Prop :=
  ∀ [DecidableEq ι] {μ : ι → X → ℝ} {ν : ι → Y → ℝ} {L : ι → Y → X → ℂ} {c : ι → ℝ},
    (∀ p x, 0 ≤ μ p x) → (∀ p y, 0 ≤ ν p y) → (∀ p, Op (μ p) (ν p) (L p) (c p)) →
    Op (fun x : ι → X => ∏ p, μ p (x p)) (fun y : ι → Y => ∏ p, ν p (y p))
      (fun y x => ∏ p, L p (y p) (x p)) (∏ p, c p)

section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma sum_equiv_fun {α β Z M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype Z]
    [AddCommMonoid M] (e : α ≃ β) (g : (β → Z) → M) : ∑ x, g x = ∑ x : α → Z, g (fun q => x (e.symm q)) :=
  (Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl _)) g).symm

lemma prodStmt_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (ih : ProdStmt X Y α) : ProdStmt X Y β := by
  intro _ μ ν L c hμ hν h a
  let : DecidableEq α := e.decidableEq
  have := ih (μ := fun p => μ (e p)) (ν := fun p => ν (e p)) (L := fun p => L (e p)) (c := fun p => c (e p))
    (fun p => hμ _) (fun p => hν _) (fun p => h _) (fun x => a (fun q => x (e.symm q)))
  have hp : ∀ {M : Type} [CommMonoid M] (g : β → M), ∏ q, g q = ∏ p, g (e p) := fun g =>
    (Equiv.prod_comp e g).symm
  dsimp only
  rw [sum_equiv_fun e, sum_equiv_fun e]
  simp only [sum_equiv_fun e, hp, Equiv.symm_apply_apply]
  convert this

lemma prodStmt_empty : ProdStmt X Y PEmpty := by
  intro _ μ ν L c _ _ _ a
  simp

lemma prodStmt_option {ι : Type*} [Fintype ι] (ih : ProdStmt X Y ι) : ProdStmt X Y (Option ι) := by
  intro _ μ ν L c hμ hν h a
  let : DecidableEq ι := Classical.decEq _
  simp only [sum_option_fun, Fintype.prod_option, Option.elim_none, Option.elim_some]
  set F : (ι → Y) → X → ℂ := fun y' x0 => ∑ x' : ι → X, (∏ p, L (some p) (y' p) (x' p)) *
    a (fun o => o.elim x0 x') with hF
  have h1 : ∀ y0 y', ∑ x0, ∑ x' : ι → X, L none y0 x0 * (∏ p, L (some p) (y' p) (x' p)) *
      a (fun o => o.elim x0 x') = ∑ x0, L none y0 x0 * F y' x0 := fun y0 y' =>
    sum_congr rfl fun x0 _ => by rw [hF, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [h1]
  have hν' : ∀ y' : ι → Y, 0 ≤ ∏ p, ν (some p) (y' p) := fun y' => prod_nonneg fun p _ => hν _ _
  calc ∑ y0, ∑ y' : ι → Y, ν none y0 * (∏ p, ν (some p) (y' p)) * ‖∑ x0, L none y0 x0 * F y' x0‖ ^ 2
      = ∑ y' : ι → Y, (∏ p, ν (some p) (y' p)) * ∑ y0, ν none y0 * ‖∑ x0, L none y0 x0 * F y' x0‖ ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun y' _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ y' : ι → Y, (∏ p, ν (some p) (y' p)) * (c none ^ 2 * ∑ x0, μ none x0 * ‖F y' x0‖ ^ 2) :=
        sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (h none (F y')) (hν' y')
    _ = c none ^ 2 * ∑ x0, μ none x0 * ∑ y' : ι → Y, (∏ p, ν (some p) (y' p)) * ‖F y' x0‖ ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ c none ^ 2 * ∑ x0, μ none x0 * ((∏ p, c (some p)) ^ 2 * ∑ x' : ι → X, (∏ p, μ (some p) (x' p)) *
          ‖a (fun o => o.elim x0 x')‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_left ?_ (hμ _ _))
          (sq_nonneg _)
        exact ih (μ := fun p => μ (some p)) (ν := fun p => ν (some p)) (L := fun p => L (some p))
          (c := fun p => c (some p)) (fun p => hμ _) (fun p => hν _) (fun p => h _)
          (fun x' => a (fun o => o.elim x0 x'))
    _ = _ := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


theorem Op.prod {ι : Type*} [Fintype ι] : ProdStmt X Y ι :=
  Fintype.induction_empty_option (P := fun ι _ => ProdStmt X Y ι)
    (fun α β _ e ih => @prodStmt_equiv X Y _ _ α β (Fintype.ofEquiv β e.symm) _ e ih)
    prodStmt_empty (fun _ _ ih => prodStmt_option ih) ι
end

/-- Cauchy–Schwarz for a weighted sum of norms -/
lemma cs_weight {Y : Type*} [Fintype Y] {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) (f g : Y → ℂ) :
    ‖∑ y, (ν y : ℂ) * (f y * g y)‖ ≤ √(∑ y, ν y * ‖f y‖ ^ 2) * √(∑ y, ν y * ‖g y‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have := Real.sum_sqrt_mul_sqrt_le univ (f := fun y => ν y * ‖f y‖ ^ 2) (g := fun y => ν y * ‖g y‖ ^ 2)
    (fun y => mul_nonneg (hν y) (sq_nonneg _)) (fun y => mul_nonneg (hν y) (sq_nonneg _))
  refine le_trans (sum_le_sum fun y _ => le_of_eq ?_) this
  rw [← Real.sqrt_mul (mul_nonneg (hν y) (sq_nonneg _)),
    show ν y * ‖f y‖ ^ 2 * (ν y * ‖g y‖ ^ 2) = (ν y * (‖f y‖ * ‖g y‖)) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (hν y) (by positivity))]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν y)]

/-- The bilinear form of a kernel is bounded by its norm. -/
lemma Op.form {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} {L : Y → X → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hν : ∀ y, 0 ≤ ν y) (h : Op μ ν L c) (a : X → ℂ) (b : Y → ℂ) :
    ‖∑ y, (ν y : ℂ) * ((∑ x, L y x * a x) * b y)‖ ≤
      c * √(∑ x, μ x * ‖a x‖ ^ 2) * √(∑ y, ν y * ‖b y‖ ^ 2) := by
  refine (cs_weight hν _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt (h a)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- A bound for the bilinear form gives a bound for the norm. -/
lemma Op.of_form {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} {L : Y → X → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (h : ∀ (a : X → ℂ) (b : Y → ℂ), ‖∑ y, (ν y : ℂ) * ((∑ x, L y x * a x) * b y)‖ ≤
      c * √(∑ x, μ x * ‖a x‖ ^ 2) * √(∑ y, ν y * ‖b y‖ ^ 2)) : Op μ ν L c := by
  intro a
  set A := ∑ x, μ x * ‖a x‖ ^ 2 with hA
  set S := ∑ y, ν y * ‖∑ x, L y x * a x‖ ^ 2 with hS
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
  have h1 := h a (fun y => (starRingEnd ℂ) (∑ x, L y x * a x))
  have h2 : ∑ y, (ν y : ℂ) * ((∑ x, L y x * a x) * (starRingEnd ℂ) (∑ x, L y x * a x)) = (S : ℂ) := by
    rw [hS]; push_cast
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_of_nonneg hS0] at h1
  simp only [RCLike.norm_conj] at h1
  rw [← hS, ← hA] at h1
  have h3 : √S ≤ c * √A := by
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero]; positivity
    · have h4 := Real.sqrt_pos.2 h0
      have h5 : √S * √S ≤ c * √A * √S := by rw [Real.mul_self_sqrt hS0]; exact h1
      exact le_of_mul_le_mul_right h5 h4
  calc S = √S ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ (c * √A) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA0]

end Packets
