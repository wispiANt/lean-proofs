module

public import Zhang113.Alternative
public import Zhang113.Equilibrium

@[expose] public section

/-! Adapted from `Bunger/Balance.lean` in our Bünger row-norm package. The weights `l` are new. -/

set_option linter.deprecated false
open Finset
noncomputable section
namespace Zhang113

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Cube (I : Type) := I → Bool

private lemma flip_sum (s : Cube I) (i : I) (f : I → ℝ) :
    ∑ j, sign (Function.update s i (!s i)) j * f j =
      (∑ j, sign s j * f j) - 2 * sign s i * f i := by
  rw [show 2 * sign s i * f i = ∑ j, if j = i then 2 * sign s i * f i else 0 by simp,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases e : j = i
  · subst j
    cases h : s i <;> simp [sign, h] <;> ring
  simp [sign, e]

lemma local_min (H : I → I → ℝ) (hs : ∀ i j, H i j = H j i) (hd : ∀ i, H i i = 0) :
    ∃ s : Cube I, ∀ i, sign s i * (∑ j, sign s j * H i j) ≤ 0 := by
  let Q := fun s : Cube I ↦ ∑ i, sign s i * ∑ j, sign s j * H i j
  obtain ⟨s,_,hm⟩ := exists_min_image univ Q univ_nonempty
  refine ⟨s, fun i ↦ ?_⟩
  have he := hm (Function.update s i (!s i)) (mem_univ _)
  unfold Q at he
  rw [flip_sum s i] at he
  simp_rw [flip_sum s i, hd, mul_zero, sub_zero, mul_sub, sum_sub_distrib] at he
  have eq : (∑ j, sign s j * (2 * sign s i * H j i)) =
      2 * sign s i * ∑ j, sign s j * H i j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hs j i]
    ring
  rw [eq] at he
  linarith

def mass (z : Cube I → I → ℝ) (p : Cube I → ℝ) (i : I) := ∑ s, p s * z s i

lemma mass_pos (z : Cube I → I → ℝ) (hz : ∀ s i, 0 < z s i)
    {p : Cube I → ℝ} (hp : p ∈ stdSimplex ℝ (Cube I)) (i : I) : 0 < mass z p i := by
  have hex : ∃ s, 0 < p s := by
    by_contra! h
    exact one_pos.not_ge (hp.2 ▸ sum_nonpos (s := univ) (fun s _ ↦ h s) : (1 : ℝ) ≤ 0)
  obtain ⟨s,hs⟩ := hex
  exact sum_pos' (fun t _ ↦ mul_nonneg (hp.1 t) (hz t i).le)
    ⟨s,mem_univ _,mul_pos hs (hz s i)⟩

def prob (z : Cube I → I → ℝ) (p : Cube I → ℝ) (i : I) (s : Cube I) :=
  p s * (z s i / mass z p i)

lemma prob_sum (z : Cube I → I → ℝ) (hz : ∀ s i, 0 < z s i)
    {p : Cube I → ℝ} (hp : p ∈ stdSimplex ℝ (Cube I)) (i : I) :
    ∑ s, prob z p i s = 1 := by
  simp only [prob, ← mul_div_assoc, ← sum_div]
  exact div_self (mass_pos z hz hp i).ne'

def moment (q : I → Cube I → ℝ) (i j : I) :=
  ∑ s, q i s * (sign s i * sign s j)

/-- Weighted balancing. -/
theorem balance (z : Cube I → I → ℝ) (hz : ∀ s i, 0 < z s i) (l : I → ℝ)
    (hl : ∀ i, 0 < l i) :
    ∃ p ∈ stdSimplex ℝ (Cube I), ∀ i j, i ≠ j →
      l i * moment (prob z p) i j + l j * moment (prob z p) j i = 0 := by
  let X := fun p ↦ moment (prob z p)
  let H := fun p i j ↦ if i = j then 0 else l i * X p i j + l j * X p j i
  let g := fun p s ↦ ∑ i, l i * (z s i / mass z p i) *
    (sign s i * ∑ j, sign s j * H p i j)
  let D := stdSimplex ℝ (Cube I)
  have hc (s i) : ContinuousOn (fun p ↦ z s i / mass z p i) D :=
    continuousOn_const.div (continuousOn_finsetSum _ fun t _ ↦
      (continuous_apply t).continuousOn.mul continuousOn_const)
        (fun _ hp ↦ (mass_pos z hz hp i).ne')
  have hx (i j) : ContinuousOn (fun p ↦ X p i j) D :=
    continuousOn_finsetSum _ fun t _ ↦
      ((continuous_apply t).continuousOn.mul (hc t i)).mul continuousOn_const
  have hh (i j) : ContinuousOn (fun p ↦ H p i j) D := by
    by_cases h : i = j
    · simp only [H, if_pos h]
      exact continuousOn_const
    simp only [H, if_neg h]
    exact (continuousOn_const.mul (hx i j)).add (continuousOn_const.mul (hx j i))
  have hg (s) : ContinuousOn (fun p ↦ g p s) D :=
    continuousOn_finsetSum _ fun i _ ↦ (continuousOn_const.mul (hc s i)).mul
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (hh i j)))
  obtain ⟨p,hp,he⟩ := equilibrium g hg
  have hs (i j) : H p i j = H p j i := by simp only [H, eq_comm, add_comm]
  have hd (i) : H p i i = 0 := by simp [H]
  obtain ⟨s,hm⟩ := local_min _ hs hd
  have hn : (∑ t, p t * g p t) ≤ 0 := (he s).trans (sum_nonpos fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hl i).le (div_nonneg (hz s i).le (mass_pos z hz hp i).le)) (hm i))
  have e : (∑ t, p t * g p t) = ∑ i, ∑ j, l i * X p i j * H p i j := by
    unfold g
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold X moment
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun t _ ↦ ?_
    unfold prob
    ring
  rw [e] at hn
  have hn' : (∑ i, ∑ j, l j * X p j i * H p j i) ≤ 0 := by rw [sum_comm]; exact hn
  have zero : (∑ i, ∑ j, H p i j ^ 2) = 0 := by
    apply le_antisymm _ (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _)
    refine le_trans (le_of_eq ?_) (add_nonpos hn hn')
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j
    · simp [h, hd]
    rw [hs j i]
    simp only [H, if_neg h]
    ring
  refine ⟨p,hp,fun i j hij ↦ ?_⟩
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg (H p i j))).mp zero i (mem_univ _)
  have h0 : H p i j = 0 := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg (H p i j))).mp hi j (mem_univ _))
  simpa only [H, if_neg hij] using h0

end Zhang113
