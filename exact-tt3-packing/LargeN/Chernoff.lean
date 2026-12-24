module

public import LargeN.CoverDefs

@[expose] public section

/-! # Chernoff bound for functions of disjoint blocks -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {α β : Type} {p : α → ℝ} {S : Finset α}

/-- The weight of `R` is nonnegative. -/
lemma bW_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (S R : Finset α) :
    0 ≤ (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i) :=
  mul_nonneg (prod_nonneg fun i _ => (hp i).1) (prod_nonneg fun i _ => sub_nonneg.2 (hp i).2)

lemma bE_mono (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f g : Finset α → ℝ} (h : ∀ R ⊆ S, f R ≤ g R) :
    bE p S f ≤ bE p S g :=
  sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (h R (mem_powerset.1 hR)) (bW_nonneg hp S R)

lemma bE_congr {f g : Finset α → ℝ} (h : ∀ R ⊆ S, f R = g R) : bE p S f = bE p S g :=
  sum_congr rfl fun R hR => by rw [h R (mem_powerset.1 hR)]

lemma bE_const (c : ℝ) : bE p S (fun _ => c) = c := by
  unfold bE
  rw [← sum_mul, ← prod_add]; simp

lemma bE_add (f g : Finset α → ℝ) : bE p S (fun R => f R + g R) = bE p S f + bE p S g := by
  simp only [bE, mul_add, sum_add_distrib]

lemma bE_smul (c : ℝ) (f : Finset α → ℝ) : bE p S (fun R => c * f R) = c * bE p S f := by
  simp only [bE, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma bE_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f : Finset α → ℝ} (h : ∀ R, 0 ≤ f R) :
    0 ≤ bE p S f := sum_nonneg fun R _ => mul_nonneg (bW_nonneg hp S R) (h R)

/-- Probability as an expectation. -/
lemma bernG_eq_bE (E : Finset α → Prop) : bernG p S E = bE p S (fun R => if E R then 1 else 0) := by
  simp only [bernG, bE, sum_filter, mul_ite, mul_one, mul_zero]

/-- `bern` is the case of equal probabilities. -/
lemma bern_eq_bernG (q : ℝ) (S : Finset α) (E : Finset α → Prop) :
    bern q S E = bernG (fun _ => q) S E := by
  unfold bern bernG
  refine sum_congr rfl fun R hR => ?_
  rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.1 (mem_filter.1 hR).1)]

lemma bernG_mono (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {E E' : Finset α → Prop}
    (h : ∀ R ⊆ S, E R → E' R) : bernG p S E ≤ bernG p S E' := by
  rw [bernG_eq_bE, bernG_eq_bE]
  refine bE_mono hp fun R hR => ?_
  have := h R hR
  by_cases a : E R
  · simp [a, this a]
  · simp only [a, if_false]; split_ifs <;> norm_num

/-- Union bound over a finite family. -/
lemma bernG_exists_le {ι : Type} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Finset ι)
    (E : ι → Finset α → Prop) :
    bernG p S (fun R => ∃ a ∈ A, E a R) ≤ ∑ a ∈ A, bernG p S (E a) := by
  simp only [bernG_eq_bE, bE]
  rw [sum_comm]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (bW_nonneg hp S R)
  have h0 : ∀ a ∈ A, (0 : ℝ) ≤ if E a R then 1 else 0 := fun a _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨a, ha, h⟩ := h
    have := single_le_sum h0 ha
    simpa [h] using this
  · exact sum_nonneg h0

/-- Two disjoint blocks are independent. -/
lemma bE_mul {Q : Finset α} (hQ : Q ⊆ S) (g h : Finset α → ℝ) :
    bE p S (fun R => g (R ∩ Q) * h (R \ Q)) = bE p Q g * bE p (S \ Q) h := by
  unfold bE
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun R => (R ∩ Q, R \ Q)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_powerset] at hR
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, sdiff_subset_sdiff hR le_rfl⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h ⊢
    exact union_subset (h.1.trans hQ) (h.2.trans sdiff_subset)
  · intro R _; ext x; simp; tauto
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h
    have h1 := fun x => @h.1 x
    have h2 := fun x => @h.2 x
    simp only [mem_sdiff] at h2
    ext x <;> simp <;> have := h1 x <;> have := h2 x <;> tauto
  · intro R hR
    rw [mem_powerset] at hR
    have e1 : ∏ i ∈ R, p i = (∏ i ∈ R ∩ Q, p i) * ∏ i ∈ R \ Q, p i :=
      (prod_inter_mul_prod_diff R Q _).symm
    have e2 : ∏ i ∈ S \ R, (1 - p i) =
        (∏ i ∈ Q \ (R ∩ Q), (1 - p i)) * ∏ i ∈ (S \ Q) \ (R \ Q), (1 - p i) := by
      rw [← prod_inter_mul_prod_diff (S \ R) Q]
      congr 2 <;> ext x <;> have := @hQ x <;> simp <;> tauto
    simp only [e1, e2]; ring

/-- Functions of disjoint blocks: the expectation of the product factors. -/
lemma bE_prod (I : Finset β) (Q : β → Finset α) (g : β → Finset α → ℝ) :
    ∀ S : Finset α, (∀ i ∈ I, Q i ⊆ S) → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) →
    bE p S (fun R => ∏ i ∈ I, g i (R ∩ Q i)) = ∏ i ∈ I, bE p (Q i) (g i) := by
  induction I using Finset.induction_on with
  | empty => intro S _ _; simp [bE_const]
  | insert i I hi ih =>
    intro S hS hd
    have hd' : ∀ j ∈ I, Disjoint (Q j) (Q i) := fun j hj =>
      hd j (mem_insert_of_mem hj) i (mem_insert_self _ _) fun e => hi (e ▸ hj)
    rw [prod_insert hi, ← ih (S \ Q i)
      (fun j hj => subset_sdiff.2 ⟨hS j (mem_insert_of_mem hj), hd' j hj⟩)
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)),
      ← bE_mul (hS i (mem_insert_self _ _))]
    refine bE_congr fun R _ => ?_
    rw [prod_insert hi]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    congr 1; ext x
    have : x ∈ Q j → x ∉ Q i := fun h => disjoint_left.1 (hd' j hj) h
    simp; tauto

/-- The exponential moment, for both signs of `y`. -/
lemma bE_exp_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {I : Finset β} {Q : β → Finset α}
    {f : β → Finset α → ℝ} {c y : ℝ} (hS : ∀ i ∈ I, Q i ⊆ S)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) (hf : ∀ i R, 0 ≤ f i R ∧ f i R ≤ c)
    (hy : |y| * c ≤ 1) :
    bE p S (fun R => Real.exp (y * ∑ i ∈ I, f i (R ∩ Q i))) ≤
      Real.exp ((y + y ^ 2 * c) * ∑ i ∈ I, bE p (Q i) (f i)) := by
  simp only [mul_sum, Real.exp_sum]
  rw [bE_prod I Q (fun i R => Real.exp (y * f i R)) S hS hd]
  refine prod_le_prod₀ (fun i _ => bE_nonneg hp fun R => (Real.exp_pos _).le) fun i _ => ?_
  have h1 : bE p (Q i) (fun R => Real.exp (y * f i R)) ≤
      bE p (Q i) (fun R => 1 + (y + y ^ 2 * c) * f i R) := by
    refine bE_mono hp fun R _ => ?_
    obtain ⟨h0, hc⟩ := hf i R
    have a : |y * f i R| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans hy
    have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a)).2
    have d : (y * f i R) ^ 2 ≤ y ^ 2 * c * f i R := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc h0) (sq_nonneg y)
      nlinarith
    linarith
  rw [bE_add, bE_const, bE_smul] at h1
  exact h1.trans (by linarith [Real.add_one_le_exp ((y + y ^ 2 * c) * bE p (Q i) (f i))])

/-- Markov's inequality in exponential form. -/
lemma bernG_le_exp (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {E : Finset α → Prop} {X : Finset α → ℝ}
    {u M : ℝ} (hE : ∀ R, E R → u ≤ X R) (hM : bE p S (fun R => Real.exp (X R)) ≤ Real.exp M) :
    bernG p S E ≤ Real.exp (M - u) := by
  have h : bernG p S E ≤ bE p S (fun R => Real.exp (-u) * Real.exp (X R)) := by
    rw [bernG_eq_bE]
    refine bE_mono hp fun R _ => ?_
    split_ifs with a
    · rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hE R a])
    · positivity
  rw [bE_smul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

theorem chernoff : ChernoffStmt := by
  intro α β p S I Q f c t hp hS hd hf hc ht
  set E := ∑ i ∈ I, bE p (Q i) (f i) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun i _ => bE_nonneg hp fun R => (hf i R).1
  have hEt : 0 < E + t := by linarith
  set s := t / (2 * c * (E + t)) with hs
  have hs0 : 0 < s := by positivity
  have hsc : s * c ≤ 1 := by
    have : s * c = t / (2 * (E + t)) := by rw [hs]; field_simp
    rw [this, div_le_one (by positivity)]; linarith
  have key : s ^ 2 * c * E - s * t ≤ -t ^ 2 / (4 * c * (E + t)) := by
    have : -t ^ 2 / (4 * c * (E + t)) - (s ^ 2 * c * E - s * t) =
        t ^ 3 / (4 * c * (E + t) ^ 2) := by rw [hs]; field_simp; ring
    have : 0 ≤ t ^ 3 / (4 * c * (E + t) ^ 2) := by positivity
    linarith
  have up := bE_exp_le (y := s) hp hS hd hf (by rwa [abs_of_pos hs0])
  have lo := bE_exp_le (y := -s) hp hS hd hf (by rwa [abs_neg, abs_of_pos hs0])
  rw [← hE] at up lo
  have h1 := bernG_le_exp hp (E := fun R => t ≤ ∑ i ∈ I, f i (R ∩ Q i) - E) (u := s * (E + t))
    (fun R h => mul_le_mul_of_nonneg_left (by linarith) hs0.le) up
  have h2 := bernG_le_exp hp (E := fun R => t ≤ E - ∑ i ∈ I, f i (R ∩ Q i)) (u := -s * (E - t))
    (fun R h => by nlinarith) lo
  have h3 : bernG p S (fun R => t ≤ |∑ i ∈ I, f i (R ∩ Q i) - E|) ≤
      bernG p S (fun R => t ≤ ∑ i ∈ I, f i (R ∩ Q i) - E) +
      bernG p S (fun R => t ≤ E - ∑ i ∈ I, f i (R ∩ Q i)) := by
    rw [bernG_eq_bE, bernG_eq_bE, bernG_eq_bE, ← bE_add]
    refine bE_mono hp fun R _ => ?_
    split_ifs with a b d d b d d <;> norm_num
    rcases le_abs.1 a with a | a
    · exact b a
    · exact d (by linarith)
  have e1 := Real.exp_le_exp.2 ((show (s + s ^ 2 * c) * E - s * (E + t) =
    s ^ 2 * c * E - s * t by ring).trans_le key)
  have e2 := Real.exp_le_exp.2 ((show (-s + (-s) ^ 2 * c) * E - -s * (E - t) =
    s ^ 2 * c * E - s * t by ring).trans_le key)
  linarith

end LargeN
