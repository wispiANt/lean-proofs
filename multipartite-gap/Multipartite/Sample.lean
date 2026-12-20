module
public import Multipartite.Graph
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Gap
open Finset Real
noncomputable section

structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable {α ι : Type} [Fintype α] [Fintype ι]

open scoped Classical
def prob (d : Law α) (P : α → Prop) : ℝ :=
  ∑ a, if P a then d.mass a else 0

theorem prob_nonneg (d : Law α) (P : α → Prop) : 0 ≤ d.prob P :=
  sum_nonneg fun a _ => ite_nonneg (d.nonneg a) le_rfl

theorem prob_mono (d : Law α) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    d.prob P ≤ d.prob Q := by
  refine sum_le_sum fun a _ => ?_
  by_cases ha : P a
  · simp [ha, h a ha]
  · simp only [ite_eq_right ha]
    exact ite_nonneg (d.nonneg a) le_rfl

theorem prob_exists (d : Law α) (P : ι → α → Prop) :
    d.prob (fun a => ∃ i, P i a) ≤ ∑ i, d.prob (P i) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun a _ => ?_
  have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ if P i a then d.mass a else 0 :=
    fun _ _ => ite_nonneg (d.nonneg _) le_rfl
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    simpa [hi] using single_le_sum hn (mem_univ i)
  · exact sum_nonneg hn

theorem exists_avoid (d : Law α) {P : α → Prop} (h : d.prob P < 1) :
    ∃ a, ¬P a := by
  by_contra! h'
  simp [prob, h', d.total] at h

variable [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
def independent (d : ∀ i, Law (β i)) : Law (∀ i, β i) where
  mass f := ∏ i, (d i).mass (f i)
  nonneg _ := prod_nonneg fun i _ => (d i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (d i).mass)]
    simp [Law.total]

def hits (P : ∀ i, β i → Prop) (f : ∀ i, β i) : ℝ :=
  ∑ i, if P i (f i) then (1 : ℝ) else 0

def mean (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) : ℝ :=
  ∑ i, (d i).prob (P i)

theorem mgf (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) (t : ℝ) :
    (∑ f, (independent d).mass f * exp (t * hits P f)) ≤
      exp (mean d P * (exp t - 1)) := by
  let g : ∀ i, β i → ℝ := fun i a =>
    (d i).mass a * exp (t * if P i a then 1 else 0)
  have he : (∑ f, (independent d).mass f * exp (t * hits P f)) =
      ∏ i, ∑ a, g i a := by
    rw [Fintype.prod_sum]
    simp only [independent, hits, mul_sum, exp_sum, prod_mul_distrib, g]
  rw [he, mean, sum_mul, exp_sum]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg ((d i).nonneg a) (exp_pos _).le) fun i _ => ?_
  refine le_trans ?_ (add_one_le_exp _)
  conv_rhs => rhs; rw [← (d i).total]
  rw [prob, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases h : P i a <;> simp [g,h]; linarith

theorem chernoff (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (independent d).prob (fun f => x ≤ hits P f) ≤
      exp (mean d P * (exp t - 1) - t*x) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), prob, sum_mul]
  refine le_trans (sum_le_sum fun f _ => ?_) (mgf d P t)
  split
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by assumption) ht)) ((independent d).nonneg f)
  · rw [zero_mul]
    exact mul_nonneg ((independent d).nonneg _) (exp_pos _).le


theorem quadratic (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : mean d P ≤ (1-u)*x) :
    (independent d).prob (fun f => x ≤ hits P f) ≤ exp (-(u^2*x)/2) := by
  refine (chernoff d P x hu).trans (exp_le_exp.mpr ?_)
  have he := exp_bound' hu hu' (n := 3) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at he
  have h₁ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (one_le_exp hu))
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hu') hx)
  have h₃ : 0 ≤ u^3*x := by positivity
  have h₄ : 0 ≤ u^4*x := by positivity
  linarith

theorem quadratic_tail (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    {x μ : ℝ} (hx : 0 < x) (hm : mean d P ≤ μ) (hle : μ ≤ x) :
    (independent d).prob (fun f => x ≤ hits P f) ≤ exp (-((x-μ)^2)/(2*x)) := by
  have hμ : 0 ≤ μ := le_trans (sum_nonneg fun i _ => prob_nonneg _ _) hm
  have hu : 0 ≤ (x-μ)/x := div_nonneg (sub_nonneg.mpr hle) hx.le
  have hu' : (x-μ)/x ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  have h : (1-(x-μ)/x)*x = μ := by field_simp; ring
  refine (quadratic d P hx.le hu hu' (by rwa [h])).trans_eq ?_
  congr 1
  field_simp

theorem log_tail (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    {x μ : ℝ} (hμ : 0 < μ) (hm : mean d P ≤ μ) (hle : μ ≤ x) :
    (independent d).prob (fun f => x ≤ hits P f) ≤ exp (-x*log (x/μ)+x-μ) := by
  have h := (one_le_div hμ).mpr hle
  refine (chernoff d P x (log_nonneg h)).trans (exp_le_exp.mpr ?_)
  rw [exp_log (by linarith : 0 < x/μ)]
  have he : μ * (x/μ) = x := by field_simp
  linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)]

theorem prob_all (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) :
    (independent d).prob (fun f => ∀ i, P i (f i)) =
      ∏ i, (d i).prob (P i) := by
  unfold prob
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  split
  · rename_i h
    simp [independent,h]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem zero_tail (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    {x : ℝ} (hx : 0 < x) (hm : mean d P = 0) :
    (independent d).prob (fun f => x ≤ hits P f) = 0 := by
  refine le_antisymm ?_ (prob_nonneg _ _)
  by_contra! h
  let p := (independent d).prob (fun f => x ≤ hits P f)
  have hp : 0 < p := h
  have hp' : p ≤ 1 := by simpa [hm] using chernoff d P x (le_refl 0)
  have ht : 0 ≤ (1 - log p)/x :=
    div_nonneg (by linarith [log_nonpos hp.le hp']) hx.le
  have hc := chernoff d P x ht
  rw [hm, zero_mul, div_mul_cancel₀ _ hx.ne'] at hc
  have : p < p := calc
    p ≤ _ := hc
    _ < exp (log p) := exp_lt_exp.mpr (by linarith)
    _ = p := exp_log hp
  exact lt_irrefl _ this

theorem prob_not (d : Law α) (P : α → Prop) :
    d.prob (fun a => ¬P a) = 1 - d.prob P := by
  rw [eq_sub_iff_add_eq, ← d.total, prob, prob, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

theorem prob_or (d : Law α) (P Q : α → Prop) :
    d.prob (fun a => P a ∨ Q a) ≤ d.prob P + d.prob Q := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases h : P a <;> by_cases k : Q a <;> simp [h,k,d.nonneg]

omit [DecidableEq ι] in
theorem union_bound (d : Law α) (P : ι → α → Prop) {r : ℝ}
    (h : ∀ i, d.prob (P i) ≤ r) :
    d.prob (fun a => ∃ i, P i a) ≤ Fintype.card ι * r := by
  refine (prob_exists d P).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem miss_bound (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop) {r : ℝ}
    (h : r ≤ mean d P) :
    (independent d).prob (fun f => ∀ i, ¬P i (f i)) ≤ exp (-r) := by
  rw [prob_all d (fun i a => ¬ P i a)]
  refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg h))
  rw [mean, ← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => prob_nonneg _ _) (fun i _ => by
    rw [prob_not]
    exact one_sub_le_exp_neg _)

theorem many_bound (d : ∀ i, Law (β i)) (P : ∀ i, β i → Prop)
    (L : ℕ) {p : ℝ} (hp : 0 ≤ p) (h : ∀ i, (d i).prob (P i) ≤ p) :
    (independent d).prob (fun f => L ≤ (univ.filter fun i => P i (f i)).card) ≤
      (Fintype.card ι : ℝ)^L * p^L := by
  let S := ↥(univ.powersetCard L : Finset (Finset ι))
  let A (s : S) (i : ι) (a : β i) := i ∈ s.val → P i a
  have ha (s : S) : (independent d).prob (fun f => ∀ i, A s i (f i)) ≤ p^L := by
    rw [prob_all d (A s)]
    have hs := (mem_powersetCard.mp s.property).2
    have he : (∏ i, if i ∈ s.val then p else 1) = p^L := by
      rw [← prod_filter]
      simp [hs]
    rw [← he]
    refine prod_le_prod₀ (fun _ _ => prob_nonneg _ _) fun i _ => ?_
    by_cases hi : i ∈ s.val
    · simpa [A,hi] using h i
    · simp [A,hi,prob,(d i).total]
  refine le_trans (prob_mono _ (Q := fun f => ∃ s : S, ∀ i, A s i (f i)) ?_)
    ((union_bound _ _ ha).trans ?_)
  · intro f hf
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hf
    exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩, fun i hi => (mem_filter.mp (hs hi)).2⟩
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp L)
    simp [S]
    exact_mod_cast Nat.choose_le_pow (Fintype.card ι) L

/-- Indexed trials hitting all large targets with few hits on each rare target. -/
theorem sparse_sample {J K : Type} [Fintype J] [Fintype K]
    (d : ∀ i, Law (β i)) (A : J → ∀ i, β i → Prop) (B : K → ∀ i, β i → Prop)
    (L : ℕ) {r p : ℝ} (hp : 0 ≤ p)
    (ha : ∀ j, r ≤ mean d (A j))
    (hb : ∀ k i, (d i).prob (B k i) ≤ p)
    (budget : Fintype.card J * exp (-r) +
      Fintype.card K * ((Fintype.card ι : ℝ)^L * p^L) < 1) :
    ∃ f : ∀ i, β i, (∀ j, ∃ i, A j i (f i)) ∧
      ∀ k, (univ.filter fun i => B k i (f i)).card < L := by
  have ca := union_bound (independent d) _ (fun j => miss_bound d (A j) (ha j))
  have cb := union_bound (independent d) _ (fun k => many_bound d (B k) L hp (hb k))
  obtain ⟨f,hf⟩ := exists_avoid (independent d)
    (lt_of_le_of_lt ((prob_or _ _ _).trans (add_le_add ca cb)) budget)
  push Not at hf
  exact ⟨f,hf⟩

end Law
end
end Gap
