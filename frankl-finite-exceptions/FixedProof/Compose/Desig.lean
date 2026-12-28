module

public import FixedProof.Greedy.Lemma33

@[expose] public section

/-! Sums over a weighted random set: the fourth moment about the mean (used for Lemma 58 (a)). -/
open Finset
open scoped BigOperators

namespace LastTools
variable {α : Type*} [DecidableEq α] {M : Finset α} {w : α → ℝ}

theorem wmean_mono' (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} {f g : Finset α → ℝ} (h : ∀ S ∈ M.powersetCard D, f S ≤ g S) : wmean M w D f ≤ wmean M w D g := by
  unfold wmean
  exact div_le_div_of_nonneg_right (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S hS)
    (prod_nonneg fun x hx => (hw x ((mem_powersetCard.mp hS).1 hx)).le)) (es_nonneg (fun x hx => (hw x hx).le) _)

omit [DecidableEq α] in
theorem wmean_congr' {D : ℕ} {f g : Finset α → ℝ} (h : ∀ S ∈ M.powersetCard D, f S = g S) : wmean M w D f = wmean M w D g := by
  unfold wmean; rw [sum_congr rfl fun S hS => by rw [h S hS]]

theorem wmean_one' (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) : wmean M w D (fun _ => 1) = 1 := by
  unfold wmean; simp only [mul_one]; exact div_self (es_pos hw hD).ne'

/-- the complement of a weighted set is weighted by the inverses -/
theorem wmean_compl (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) (f : Finset α → ℝ) :
    wmean M w D (fun S => f (M \ S)) = wmean M (fun x => (w x)⁻¹) (M.card - D) f := by
  have P : 0 < ∏ x ∈ M, w x := prod_pos hw
  have key : ∀ g : Finset α → ℝ, ∑ S ∈ M.powersetCard D, (∏ x ∈ S, w x) * g (M \ S) = (∏ x ∈ M, w x) * ∑ S ∈ M.powersetCard (M.card - D), (∏ x ∈ S, (w x)⁻¹) * g S := fun g => by
    rw [mul_sum]
    refine sum_bij' (fun S _ => M \ S) (fun S _ => M \ S) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_)
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h1, h2]⟩
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset h1, h2]; omega⟩
    · exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hS).1
    · exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hS).1
    · have h1 := (mem_powersetCard.mp hS).1
      have : ∏ x ∈ M \ S, w x ≠ 0 := (prod_pos fun x hx => hw x (mem_sdiff.mp hx).1).ne'
      rw [← prod_sdiff h1, prod_inv_distrib]; field_simp
  unfold wmean
  rw [key f]
  have : es M w D = (∏ x ∈ M, w x) * es M (fun x => (w x)⁻¹) (M.card - D) := by
    have := key fun _ => 1
    simpa [es] using this
  rw [this, mul_div_mul_left _ _ P.ne']

theorem exp_bd {x : ℝ} (h0 : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h0)).2; linarith

/-- the exponential moment, both signs -/
theorem wmean_exp (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) {a : α → ℝ} (ha : ∀ x ∈ M, 0 ≤ a x) (h1 : ∀ x ∈ M, a x ≤ 1) :
    wmean M w D (fun S => Real.exp (∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x})) ≤ Real.exp (∑ x ∈ M, a x ^ 2 * wincl M w D {x}) ∧
    wmean M w D (fun S => Real.exp (-(∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}))) ≤ Real.exp (∑ x ∈ M, a x ^ 2 * wincl M w D {x}) := by
  have p0 : ∀ x, 0 ≤ wincl M w D {x} := fun x => by
    unfold wincl
    have := wmean_mono' hw (D := D) (f := fun _ => 0) (g := fun S => if {x} ⊆ S then (1 : ℝ) else 0) fun S _ => by split <;> norm_num
    simpa [wmean] using this
  constructor
  · have k := wmean_prod_le hw hD (A := M) le_rfl (a := fun x => Real.exp (a x) - 1) fun x hx => by have := Real.add_one_le_exp (a x); have := ha x hx; linarith
    have e : wmean M w D (fun S => Real.exp (∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x})) =
        Real.exp (-∑ x ∈ M, a x * wincl M w D {x}) * wmean M w D (fun S => ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * if x ∈ S then 1 else 0)) := by
      unfold wmean
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun S hS => ?_
      have hS := (mem_powersetCard.mp hS).1
      have : ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * if x ∈ S then 1 else 0) = Real.exp (∑ x ∈ S, a x) := by
        rw [Real.exp_sum, ← prod_subset hS (f := fun x => (1 + (Real.exp (a x) - 1) * if x ∈ S then 1 else 0)) fun x _ hx => by simp [hx]]
        exact prod_congr rfl fun x hx => by simp [hx]
      beta_reduce
      rw [this, sub_eq_add_neg, Real.exp_add]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left k (Real.exp_nonneg _)).trans ?_
    have : ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * wincl M w D {x}) ≤ Real.exp (∑ x ∈ M, (a x + a x ^ 2) * wincl M w D {x}) := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun x hx => ?_) fun x hx => ?_
      · have := Real.add_one_le_exp (a x); have := ha x hx
        have := mul_nonneg (by linarith : 0 ≤ Real.exp (a x) - 1) (p0 x); linarith
      · have h2 := exp_bd (x := a x) (abs_le.mpr ⟨by linarith [ha x hx], h1 x hx⟩)
        have := mul_le_mul_of_nonneg_right (by linarith : Real.exp (a x) - 1 ≤ a x + a x ^ 2) (p0 x)
        have := Real.add_one_le_exp ((a x + a x ^ 2) * wincl M w D {x}); linarith
    refine (mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    simp only [add_mul, sum_add_distrib]; ring
  · have hw' : ∀ x ∈ M, 0 < (w x)⁻¹ := fun x hx => inv_pos.mpr (hw x hx)
    have hD' : M.card - D ≤ M.card := by omega
    have k := wmean_prod_le hw' hD' (A := M) le_rfl (a := fun x => Real.exp (a x) - 1) fun x hx => by have := Real.add_one_le_exp (a x); have := ha x hx; linarith
    have q : ∀ x ∈ M, wincl M (fun x => (w x)⁻¹) (M.card - D) {x} = 1 - wincl M w D {x} := fun x hx => by
      unfold wincl
      rw [← wmean_compl hw hD, eq_sub_iff_add_eq]
      conv_rhs => rw [← wmean_one' hw hD]
      unfold wmean
      rw [← add_div, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun S _ => ?_
      by_cases h : x ∈ S <;> simp [h, hx]
    rw [← wmean_compl hw hD] at k
    have e : wmean M w D (fun S => Real.exp (-(∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}))) =
        Real.exp (∑ x ∈ M, a x * wincl M w D {x} - ∑ x ∈ M, a x) * wmean M w D (fun S => ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * if x ∈ M \ S then 1 else 0)) := by
      unfold wmean
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun S hS => ?_
      have hS := (mem_powersetCard.mp hS).1
      have : ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * if x ∈ M \ S then 1 else 0) = Real.exp (∑ x ∈ M \ S, a x) := by
        rw [Real.exp_sum, ← prod_subset (s₁ := M \ S) sdiff_subset (f := fun x => (1 + (Real.exp (a x) - 1) * if x ∈ M \ S then 1 else 0)) fun x _ hx => by rw [ite_eq_right hx]; ring]
        exact prod_congr rfl fun x hx => by rw [ite_eq_left hx]; ring
      beta_reduce
      rw [this, mul_left_comm, ← Real.exp_add]; congr 2
      have := sum_sdiff hS (f := a)
      linarith
    rw [e]
    refine (mul_le_mul_of_nonneg_left k (Real.exp_nonneg _)).trans ?_
    have : ∏ x ∈ M, (1 + (Real.exp (a x) - 1) * wincl M (fun x => (w x)⁻¹) (M.card - D) {x}) ≤ Real.exp (∑ x ∈ M, (a x + (-a x + a x ^ 2) * wincl M w D {x})) := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ (fun x hx => ?_) fun x hx => ?_
      · have := Real.add_one_le_exp (a x); have := ha x hx
        have p1 : 0 ≤ wincl M (fun x => (w x)⁻¹) (M.card - D) {x} := by
          unfold wincl
          have := wmean_mono' hw' (D := M.card - D) (f := fun _ => 0) (g := fun S => if {x} ⊆ S then (1 : ℝ) else 0) fun S _ => by split <;> norm_num
          simpa [wmean] using this
        have := mul_nonneg (by linarith : 0 ≤ Real.exp (a x) - 1) p1; linarith
      · rw [q x hx, Real.exp_add]
        have h2 := exp_bd (x := -a x) (by rw [abs_neg]; exact abs_le.mpr ⟨by linarith [ha x hx], h1 x hx⟩)
        have e : 1 + (Real.exp (a x) - 1) * (1 - wincl M w D {x}) = Real.exp (a x) * (1 + (Real.exp (-a x) - 1) * wincl M w D {x}) := by
          have : Real.exp (a x) * Real.exp (-a x) = 1 := by rw [← Real.exp_add]; simp
          linear_combination (-wincl M w D {x}) * this
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have := mul_le_mul_of_nonneg_right (by linarith [neg_sq (a x)] : Real.exp (-a x) - 1 ≤ -a x + a x ^ 2) (p0 x)
        have := Real.add_one_le_exp ((-a x + a x ^ 2) * wincl M w D {x}); linarith
    refine (mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    simp only [add_mul, sum_add_distrib, neg_mul, sum_neg_distrib]; ring

theorem four_exp (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 4 ≤ 24 * Real.exp y := fun y hy => by
    have := Real.pow_div_factorial_le_exp y hy 4
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this; linarith
  rcases le_total 0 x with hx | hx
  · have := h x hx; have := Real.exp_pos (-x); linarith
  · have h2 := h (-x) (by linarith); have := Real.exp_pos x
    rw [show (-x) ^ 4 = x ^ 4 by ring] at h2; linarith

/-- the fourth moment about the mean, nonnegative summands -/
theorem wmean_four_pos (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) {a : α → ℝ} (ha : ∀ x ∈ M, 0 ≤ a x) {A p Q : ℝ} (hA : 0 < A) (h1 : ∀ x ∈ M, a x ≤ A)
    (h0 : 0 ≤ p) (hp : ∀ x ∈ M, wincl M w D {x} ≤ p) (hQ : ∑ x ∈ M, a x ^ 2 ≤ A ^ 2 * Q) (Q0 : 0 ≤ Q) :
    wmean M w D (fun S => (∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}) ^ 4) ≤ 144 * (A * (1 + √(p * Q))) ^ 4 := by
  have q0 := Real.sqrt_nonneg (p * Q)
  set T := A * (1 + √(p * Q)) with hT
  have T0 : 0 < T := by positivity
  have TA : A ≤ T := by rw [hT]; nlinarith
  obtain ⟨e1, e2⟩ := wmean_exp hw hD (a := fun x => a x / T) (fun x hx => div_nonneg (ha x hx) T0.le) fun x hx => by rw [div_le_one T0]; exact (h1 x hx).trans TA
  have V : ∑ x ∈ M, (a x / T) ^ 2 * wincl M w D {x} ≤ 1 := by
    calc _ ≤ ∑ x ∈ M, (a x / T) ^ 2 * p := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hp x hx) (sq_nonneg _)
      _ = (∑ x ∈ M, a x ^ 2) * p / T ^ 2 := by rw [← sum_mul]; simp only [div_pow]; rw [← sum_div]; ring
      _ ≤ A ^ 2 * Q * p / T ^ 2 := by gcongr
      _ ≤ 1 := by
        rw [div_le_one (by positivity), hT, mul_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := Real.sq_sqrt (mul_nonneg h0 Q0); nlinarith
  have hE := Real.exp_le_exp.mpr V
  have hexp : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have ef : ∀ S : Finset α, ∑ x ∈ S, a x / T - ∑ x ∈ M, a x / T * wincl M w D {x} = (∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}) / T := fun S => by
    rw [sub_div, sum_div, sum_div]; congr 1; exact sum_congr rfl fun x _ => by ring
  simp only [ef] at e1 e2
  calc _ ≤ wmean M w D (fun S => 24 * T ^ 4 * Real.exp ((∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}) / T)) +
        wmean M w D (fun S => 24 * T ^ 4 * Real.exp (-((∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}) / T))) := by
        rw [wmean, wmean, wmean, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (es_nonneg (fun x hx => (hw x hx).le) _)
        rw [← sum_add_distrib]
        refine sum_le_sum fun S hS => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun x hx => (hw x ((mem_powersetCard.mp hS).1 hx)).le)
        have := four_exp ((∑ x ∈ S, a x - ∑ x ∈ M, a x * wincl M w D {x}) / T)
        rw [div_pow, div_le_iff₀ (by positivity)] at this; linarith
    _ ≤ 24 * T ^ 4 * 3 + 24 * T ^ 4 * 3 := by
        rw [wmean_mul_const, wmean_mul_const]
        exact add_le_add (mul_le_mul_of_nonneg_left (e1.trans (hE.trans hexp)) (by positivity)) (mul_le_mul_of_nonneg_left (e2.trans (hE.trans hexp)) (by positivity))
    _ = _ := by ring

theorem four_three (x y z : ℝ) : (x - y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x - y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z)]
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - z ^ 2)]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith

/-- the fourth moment, any signs -/
theorem wmean_four (hw : ∀ x ∈ M, 0 < w x) {D : ℕ} (hD : D ≤ M.card) {c : α → ℝ} {A p Q E : ℝ} (hA : 0 < A) (h1 : ∀ x ∈ M, |c x| ≤ A)
    (h0 : 0 ≤ p) (hp : ∀ x ∈ M, wincl M w D {x} ≤ p) (hQ : ∑ x ∈ M, c x ^ 2 ≤ A ^ 2 * Q) (Q0 : 0 ≤ Q) (hE : |∑ x ∈ M, c x * wincl M w D {x}| ≤ E) :
    wmean M w D (fun S => (∑ x ∈ S, c x) ^ 4) ≤ 7776 * (A * (1 + √(p * Q))) ^ 4 + 27 * E ^ 4 := by
  have b : ∀ x, max (c x) 0 ^ 2 ≤ c x ^ 2 ∧ max (-c x) 0 ^ 2 ≤ c x ^ 2 := fun x => by
    rcases le_total 0 (c x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; constructor <;> nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; constructor <;> nlinarith
  have p1 := wmean_four_pos hw hD (a := fun x => max (c x) 0) (fun _ _ => le_max_right _ _) hA (fun x hx => max_le ((le_abs_self _).trans (h1 x hx)) hA.le) h0 hp
    ((sum_le_sum fun x _ => (b x).1).trans hQ) Q0
  have p2 := wmean_four_pos hw hD (a := fun x => max (-c x) 0) (fun _ _ => le_max_right _ _) hA (fun x hx => max_le ((neg_le_abs _).trans (h1 x hx)) hA.le) h0 hp
    ((sum_le_sum fun x _ => (b x).2).trans hQ) Q0
  have e : ∀ x, c x = max (c x) 0 - max (-c x) 0 := fun x => by
    rcases le_total 0 (c x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have E4 : (∑ x ∈ M, c x * wincl M w D {x}) ^ 4 ≤ E ^ 4 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (∑ x ∈ M, c x * wincl M w D {x}) ^ 4), abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 4
  calc _ ≤ wmean M w D (fun S => 27 * ((∑ x ∈ S, max (c x) 0 - ∑ x ∈ M, max (c x) 0 * wincl M w D {x}) ^ 4) + 27 * ((∑ x ∈ S, max (-c x) 0 - ∑ x ∈ M, max (-c x) 0 * wincl M w D {x}) ^ 4) +
        27 * (∑ x ∈ M, c x * wincl M w D {x}) ^ 4) := wmean_mono' hw fun S _ => by
        have := four_three (∑ x ∈ S, max (c x) 0 - ∑ x ∈ M, max (c x) 0 * wincl M w D {x}) (∑ x ∈ S, max (-c x) 0 - ∑ x ∈ M, max (-c x) 0 * wincl M w D {x}) (∑ x ∈ M, c x * wincl M w D {x})
        have e1 : ∑ x ∈ S, c x = ∑ x ∈ S, max (c x) 0 - ∑ x ∈ S, max (-c x) 0 := by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => e x
        have e2 : ∑ x ∈ M, c x * wincl M w D {x} = ∑ x ∈ M, max (c x) 0 * wincl M w D {x} - ∑ x ∈ M, max (-c x) 0 * wincl M w D {x} := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by rw [← sub_mul, ← e x]
        have e3 : ∑ x ∈ S, c x = (∑ x ∈ S, max (c x) 0 - ∑ x ∈ M, max (c x) 0 * wincl M w D {x}) - (∑ x ∈ S, max (-c x) 0 - ∑ x ∈ M, max (-c x) 0 * wincl M w D {x}) +
          ∑ x ∈ M, c x * wincl M w D {x} := by rw [e1, e2]; ring
        rw [← e3] at this; linarith
    _ = 27 * wmean M w D (fun S => (∑ x ∈ S, max (c x) 0 - ∑ x ∈ M, max (c x) 0 * wincl M w D {x}) ^ 4) +
        27 * wmean M w D (fun S => (∑ x ∈ S, max (-c x) 0 - ∑ x ∈ M, max (-c x) 0 * wincl M w D {x}) ^ 4) + 27 * (∑ x ∈ M, c x * wincl M w D {x}) ^ 4 := by
        have ad : ∀ f g : Finset α → ℝ, wmean M w D (fun S => f S + g S) = wmean M w D f + wmean M w D g := fun f g => by
          unfold wmean; rw [← add_div, ← sum_add_distrib]; simp only [mul_add]
        rw [ad, ad, wmean_mul_const, wmean_mul_const, wmean_const hw hD]
    _ ≤ _ := by linarith

/-- the inclusion probabilities are of the order of the density -/
theorem wincl_le_dens (hw : ∀ x ∈ M, 0 < w x) {W : ℝ} (hW : ∀ x ∈ M, w x ≤ W) {D : ℕ} (hD : D ≤ M.card) (hs : 2 * (D * W) ≤ ∑ x ∈ M, w x) (h0 : 0 < ∑ x ∈ M, w x) {x : α} (hx : x ∈ M) :
    wincl M w D {x} ≤ 2 * W * D / ∑ x ∈ M, w x := by
  rcases D with _ | k
  · simp [wincl, wmean]
  have hw0 : ∀ x ∈ M, 0 ≤ w x := fun x hx => (hw x hx).le
  have W0 : 0 ≤ W := (hw0 x hx).trans (hW x hx)
  rw [wincl_singleton hx, div_le_div_iff₀ (es_pos hw hD) h0]
  have h1 := le_es_succ hw0 hW k
  have h2 : es (M.erase x) w k ≤ es M w k := sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset _ _)) fun S hS _ =>
    prod_nonneg fun y hy => hw0 y ((mem_powersetCard.1 hS).1 hy)
  have n0 : 0 ≤ es (M.erase x) w k := es_nonneg (fun y hy => hw0 y (mem_of_mem_erase hy)) k
  have n1 : 0 ≤ es M w k := es_nonneg hw0 k
  push_cast at hs ⊢
  have h3 : (∑ x ∈ M, w x) / 2 * es M w k ≤ (k + 1) * es M w (k + 1) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ n1) h1
    nlinarith
  calc _ ≤ W * es M w k * ∑ x ∈ M, w x := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (hW x hx) h2 n0 W0) h0.le
    _ = 2 * W * ((∑ x ∈ M, w x) / 2 * es M w k) := by ring
    _ ≤ 2 * W * ((k + 1) * es M w (k + 1)) := by gcongr
    _ = _ := by ring

end LastTools
