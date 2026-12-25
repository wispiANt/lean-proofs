module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset
open scoped Classical

/-- A finitely supported probability law, by its weights. -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

namespace Law
variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (μ : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑ ω, μ.p ω * f ω

/-- Probability of an event. -/
def pr (s : Ω → Prop) : ℝ := μ.E fun ω => if s ω then 1 else 0

theorem E_const (a : ℝ) : μ.E (fun _ => a) = a := by
  rw [E,← sum_mul,μ.total,one_mul]

theorem E_add (f g : Ω → ℝ) : μ.E (fun ω => f ω + g ω) = μ.E f + μ.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem E_sub (f g : Ω → ℝ) : μ.E (fun ω => f ω - g ω) = μ.E f - μ.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem E_mul (a : ℝ) (f : Ω → ℝ) : μ.E (fun ω => a * f ω) = a * μ.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_mul_right (a : ℝ) (f : Ω → ℝ) : μ.E (fun ω => f ω * a) = μ.E f * a := by
  simp only [E,sum_mul,mul_assoc]

theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : μ.E f ≤ μ.E g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.E f :=
  sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

theorem pr_nonneg (s : Ω → Prop) : 0 ≤ μ.pr s :=
  μ.E_nonneg fun ω => by split <;> norm_num

theorem pr_mono {s t : Ω → Prop} (h : ∀ ω, s ω → t ω) : μ.pr s ≤ μ.pr t :=
  μ.E_mono fun ω => by
    by_cases a : s ω
    · simp [a,h ω a]
    · simp only [a,↓reduceIte]; split <;> norm_num

/-- Union bound, returning one outcome avoiding every bad event. -/
theorem avoid {ι : Type*} [Fintype ι] (bad : ι → Ω → Prop) (b : ι → ℝ)
    (h : ∀ i, μ.pr (bad i) ≤ b i) (hb : ∑ i, b i < 1) : ∃ ω, ∀ i, ¬ bad i ω := by
  by_contra! hn
  have h1 : (1:ℝ) ≤ μ.E (fun ω => ∑ i, if bad i ω then 1 else 0) := by
    refine (μ.E_const 1).symm.le.trans (μ.E_mono fun ω => ?_)
    obtain ⟨i,hi⟩ := hn ω
    have : (1:ℝ) = if bad i ω then 1 else 0 := by simp [hi]
    refine this.le.trans ?_
    exact single_le_sum (f := fun i => if bad i ω then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) (mem_univ i)
  rw [E_sum] at h1
  exact absurd (h1.trans (sum_le_sum fun i _ => h i)) hb.not_ge

/-- Draw ω, then an outcome of the law indexed by ω. -/
def bind (κ : Ω → Law Λ) : Law (Ω × Λ) where
  p z := μ.p z.1 * (κ z.1).p z.2
  nonneg z := mul_nonneg (μ.nonneg _) ((κ _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,(κ _).total,mul_one,μ.total]

theorem E_bind (κ : Ω → Law Λ) (f : Ω × Λ → ℝ) :
    (μ.bind κ).E f = μ.E fun ω => (κ ω).E fun l => f (ω,l) := by
  simp only [E,bind,Fintype.sum_prod_type,mul_sum,mul_assoc]

def pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (ν : ∀ i, Law (X i)) : Law (∀ i, X i) where
  p z := ∏ i, (ν i).p (z i)
  nonneg z := prod_nonneg fun i _ => (ν i).nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [(ν _).total,prod_const_one]

section pi
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)] (ν : ∀ i, Law (X i))

theorem E_pi_prod (f : ∀ i, X i → ℝ) :
    (pi ν).E (fun z => ∏ i, f i (z i)) = ∏ i, (ν i).E (f i) := by
  simp only [E,pi,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i x => (ν i).p x * f i x).symm

theorem E_pi_one (i : ι) (f : X i → ℝ) : (pi ν).E (fun z => f (z i)) = (ν i).E f := by
  let g : ∀ j, X j → ℝ := fun j x => if h : j = i then f (h ▸ x) else 1
  have h := E_pi_prod ν g
  rw [prod_eq_single i] at h
  · convert h using 2
    · funext z
      rw [prod_eq_single i]
      · simp [g]
      · intro j _ hj; simp [g,hj]
      · simp
    · funext x; simp [g]
  · intro j _ hj
    simp only [g,hj,↓reduceDIte,E_const]
  · simp

theorem E_pi_two {i j : ι} (hij : i ≠ j) (f : X i → ℝ) (g : X j → ℝ) :
    (pi ν).E (fun z => f (z i) * g (z j)) = (ν i).E f * (ν j).E g := by
  let u : ∀ l, X l → ℝ := fun l x => if h : l = i then f (h ▸ x) else
    if h : l = j then g (h ▸ x) else 1
  have key (v : ι → ℝ) (hv : ∀ l, l ≠ i → l ≠ j → v l = 1) : ∏ l, v l = v i * v j := by
    rw [← prod_pair hij]
    refine (prod_subset (subset_univ _) fun l _ hl => ?_).symm
    simp only [mem_insert,mem_singleton,not_or] at hl
    exact hv l hl.1 hl.2
  have h := E_pi_prod ν u
  rw [key _ (fun l a b => by simp only [u,a,b,↓reduceDIte,E_const])] at h
  convert h using 2
  · funext z
    rw [key _ (fun l a b => by simp only [u,a,b,↓reduceDIte])]
    simp [u,hij.symm]
  · simp [u]
  · simp [u,hij.symm]

end pi

def unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  p _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem unif_equiv [Nonempty Ω] [Nonempty Λ] (e : Ω ≃ Λ) (f : Λ → ℝ) :
    (unif Ω).E (fun ω => f (e ω)) = (unif Λ).E f := by
  simp only [E,unif,← mul_sum,e.sum_comp,Fintype.card_congr e]

/-- Every exponential moment is at most that of a centered Gaussian of
variance v around the mean. -/
def Sub (f : Ω → ℝ) (v : ℝ) : Prop :=
  ∀ t : ℝ, μ.E (fun ω => Real.exp (t * f ω)) ≤ Real.exp (t * μ.E f + t^2 * v / 2)

theorem exp_chord {x b : ℝ} (hb : 0 < b) (hx : |x| ≤ b) :
    Real.exp x ≤ Real.cosh b + x * (Real.sinh b / b) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h := convexOn_exp.2 (Set.mem_univ b) (Set.mem_univ (-b))
    (div_nonneg (by linarith : 0 ≤ b + x) (by linarith : 0 ≤ 2*b))
    (div_nonneg (by linarith : 0 ≤ b - x) (by linarith : 0 ≤ 2*b))
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have e1 : (b + x) / (2*b) * b + (b - x) / (2*b) * -b = x := by field_simp; ring
  have e2 : (b + x) / (2*b) * Real.exp b + (b - x) / (2*b) * Real.exp (-b) =
      Real.cosh b + x * (Real.sinh b / b) := by
    rw [Real.cosh_eq,Real.sinh_eq]; field_simp; ring
  rwa [e1,e2] at h

variable {μ}

theorem Sub.of_bounded {f : Ω → ℝ} {b : ℝ} (h : ∀ ω, |f ω - μ.E f| ≤ b) :
    μ.Sub f (b^2) := by
  intro t
  have hn : Nonempty Ω := by
    by_contra hn
    have := μ.total
    simp only [not_nonempty_iff] at hn
    simp at this
  have hb : 0 ≤ b := (abs_nonneg _).trans (h hn.some)
  have split (ω) : Real.exp (t * f ω) =
      Real.exp (t * μ.E f) * Real.exp (t * (f ω - μ.E f)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [split,E_mul,Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases (mul_nonneg (abs_nonneg t) hb).eq_or_lt with hz | hz
  · have z (ω) : t * (f ω - μ.E f) = 0 := by
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg _)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (h ω) (abs_nonneg t)).trans hz.ge
    simp only [z,Real.exp_zero,E_const]
    exact Real.one_le_exp (by positivity)
  · have step (ω) : Real.exp (t * (f ω - μ.E f)) ≤ Real.cosh (|t| * b) +
        (t * (f ω - μ.E f)) * (Real.sinh (|t| * b) / (|t| * b)) := by
      apply exp_chord hz
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h ω) (abs_nonneg t)
    refine (μ.E_mono step).trans ?_
    rw [E_add,E_const,E_mul_right,E_mul,E_sub,E_const,sub_self,mul_zero,zero_mul,add_zero]
    refine (Real.cosh_le_exp_half_sq _).trans_eq ?_
    rw [mul_pow,sq_abs]

theorem Sub.bind {κ : Ω → Law Λ} {f : Ω × Λ → ℝ} {v w : ℝ}
    (h : ∀ ω, (κ ω).Sub (fun l => f (ω,l)) w)
    (hm : μ.Sub (fun ω => (κ ω).E fun l => f (ω,l)) v) : (μ.bind κ).Sub f (v + w) := by
  intro t
  rw [E_bind,E_bind]
  refine (μ.E_mono fun ω => h ω t).trans ?_
  simp only [Real.exp_add,E_mul_right]
  refine (mul_le_mul_of_nonneg_right (hm t) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  ring_nf

theorem Sub.pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {ν : ∀ i, Law (X i)} {f : ∀ i, X i → ℝ} {v : ι → ℝ} (h : ∀ i, (ν i).Sub (f i) (v i)) :
    (Law.pi ν).Sub (fun z => ∑ i, f i (z i)) (∑ i, v i) := by
  intro t
  simp only [mul_sum,Real.exp_sum]
  rw [E_pi_prod ν (fun i x => Real.exp (t * f i x))]
  refine (prod_le_prod₀ (fun i _ => (ν i).E_nonneg fun _ => (Real.exp_pos _).le)
    fun i _ => h i t).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [E_sum,sum_add_distrib,mul_sum,Finset.sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [E_pi_one ν i (f i)]

theorem Sub.mono {f : Ω → ℝ} {v w : ℝ} (h : μ.Sub f v) (hv : v ≤ w) : μ.Sub f w := fun t =>
  (h t).trans (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_left hv (sq_nonneg t); linarith))

theorem Sub.neg {f : Ω → ℝ} {v : ℝ} (h : μ.Sub f v) : μ.Sub (fun ω => - f ω) v := by
  intro t
  have := h (-t)
  have e : μ.E (fun ω => - f ω) = - μ.E f := by
    simpa using μ.E_mul (-1) f
  rw [e]
  simpa using this

theorem Sub.upper {f : Ω → ℝ} {v a : ℝ} (h : μ.Sub f v) (hv : 0 < v) (ha : 0 ≤ a) :
    μ.pr (fun ω => μ.E f + a ≤ f ω) ≤ Real.exp (-(a^2 / (2*v))) := by
  let t := a / v
  have ht : 0 ≤ t := div_nonneg ha hv.le
  have step (ω) : (if μ.E f + a ≤ f ω then (1:ℝ) else 0) ≤
      Real.exp (-(t * (μ.E f + a))) * Real.exp (t * f ω) := by
    rw [← Real.exp_add]
    split
    · rename_i g
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left g ht
      linarith
    · exact (Real.exp_pos _).le
  refine (μ.E_mono step).trans ?_
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  simp only [t]
  field_simp
  ring

theorem Sub.lower {f : Ω → ℝ} {v a : ℝ} (h : μ.Sub f v) (hv : 0 < v) (ha : 0 ≤ a) :
    μ.pr (fun ω => f ω ≤ μ.E f - a) ≤ Real.exp (-(a^2 / (2*v))) := by
  refine le_trans (μ.pr_mono ?_) (h.neg.upper hv ha)
  intro ω hω
  have e : μ.E (fun ω => - f ω) = - μ.E f := by simpa using μ.E_mul (-1) f
  rw [e]
  linarith

theorem Sub.equiv [Nonempty Ω] [Nonempty Λ] (e : Ω ≃ Λ) {f : Λ → ℝ} {v : ℝ}
    (h : (unif Ω).Sub (fun ω => f (e ω)) v) : (unif Λ).Sub f v := by
  intro t
  have := h t
  rwa [unif_equiv e f,unif_equiv e (fun l => Real.exp (t * f l))] at this

end Law
end BrualdiShen.Sampling
