module

public import Gram.Model

@[expose] public section

open Matrix Finset Real
noncomputable section
namespace Gram.Transfer

/-- Normalized level transfer. The top and bottom rows drop the missing step. -/
def Y (m : ℕ) (t v : ℕ → ℝ) (z : ℝ) : Mat (m+1) := Matrix.of fun i j =>
  (if h : i.val < m then if j = ⟨i.val+1, by omega⟩ then 1 else 0 else 0) +
  (if j = i then z * t i.val else 0) +
  (if h : 0 < i.val then if j = ⟨i.val-1, by omega⟩ then z^2 * v i.val else 0 else 0)

def cost (t v : ℕ → ℝ) (k : ℕ) := t k + 2 * v k
def weight (t v : ℕ → ℝ) (z : ℝ) (k : ℕ) :=
  ∏ i ∈ range k, (1 - z * cost t v i)

variable {m : ℕ} {t v : ℕ → ℝ} {z : ℝ}

structure Rates (m : ℕ) (t v : ℕ → ℝ) : Prop where
  stay : ∀ k ≤ m, 0 ≤ t k
  down : ∀ k ≤ m, 0 ≤ v k
  small : ∀ k ≤ m, cost t v k ≤ 1/2

lemma Rates.nonneg (h : Rates m t v) (k : ℕ) (hk : k ≤ m) : 0 ≤ cost t v k :=
  add_nonneg (h.stay k hk) (mul_nonneg (by norm_num) (h.down k hk))

lemma Rates.entry (h : Rates m t v) (hz : 0 ≤ z) (i j : Fin (m+1)) : 0 ≤ Y m t v z i j := by
  have ht := h.stay i (by omega)
  have hv := h.down i (by omega)
  simp only [Y, of_apply]
  split_ifs <;> positivity

lemma factor {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith

lemma Rates.scale (h : Rates m t v) (hz : z ≤ 1) (k : ℕ) (hk : k ≤ m) :
    z * cost t v k ≤ 1/2 :=
  (mul_le_of_le_one_left (h.nonneg k hk) hz).trans (h.small k hk)

lemma Rates.interval (h : Rates m t v) (hz : 0 ≤ z) (hu : z ≤ 1) (k : ℕ) (hk : k ≤ m) :
    exp (-(2*z*(∑ i ∈ range m, cost t v i))) ≤ weight t v z k ∧ weight t v z k ≤ 1 := by
  have hi (i : ℕ) (hi : i ∈ range k) : i ≤ m := (mem_range.mp hi).le.trans hk
  constructor
  · have hlo : (∑ i ∈ range k, cost t v i) ≤ ∑ i ∈ range m, cost t v i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ =>
        h.nonneg i (mem_range.mp hi).le
    refine le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hlo
      (show 0 ≤ 2*z by positivity)))) ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i hi'
    rw [mul_assoc]
    exact factor (mul_nonneg hz (h.nonneg _ (hi i hi'))) (h.scale hu _ (hi i hi'))
  · exact prod_le_one₀ (fun i h' => by linarith [h.scale hu i (hi i h')])
      (fun i h' => sub_le_self _ (mul_nonneg hz (h.nonneg i (hi i h'))))

lemma Rates.super (h : Rates m t v) (hz : 0 ≤ z) (hu : z ≤ 1) (i : Fin (m+1)) :
    (Y m t v z *ᵥ (fun j => weight t v z j.val)) i ≤ weight t v z i.val := by
  let f := weight t v z
  have hf (k : ℕ) (hk : k ≤ m) : 0 ≤ f k :=
    (exp_pos _).le.trans (h.interval hz hu k hk).1
  have recF (k : ℕ) : f (k+1) = f k * (1 - z * cost t v k) := prod_range_succ _ k
  have hk : i.val ≤ m := by omega
  have hd : z^2 * v i.val * f (i.val-1) ≤ z * v i.val * (2*f i.val) := by
    apply mul_le_mul _ _ (hf _ (by omega)) (mul_nonneg hz (h.down _ hk))
    · exact mul_le_mul_of_nonneg_right (by nlinarith : z^2 ≤ z) (h.down _ hk)
    · by_cases he : i.val = 0
      · simp [he]; linarith [hf 0 (by omega)]
      have eq := recF (i.val-1)
      rw [Nat.sub_add_cancel (by omega)] at eq
      nlinarith [mul_le_mul_of_nonneg_left (h.scale hu (i.val-1) (by omega))
        (hf (i.val-1) (by omega))]
  have key : f (i.val+1) + z*t i.val*f i.val + z^2*v i.val*f (i.val-1) ≤ f i.val := by
    rw [recF]
    unfold cost
    linarith
  have up := recF i.val
  have hu' : 0 ≤ f (i.val+1) := up.symm ▸ mul_nonneg (hf _ hk)
    (by linarith [h.scale hu _ hk])
  have hd' : 0 ≤ z^2*v i.val*f (i.val-1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (h.down _ hk)) (hf _ (by omega))
  change (∑ j, Y m t v z i j * f j.val) ≤ f i.val
  by_cases a : i.val < m <;> by_cases b : 0 < i <;>
    simp [Y, a, b, add_mul, sum_add_distrib, ite_mul] <;> linarith

/-- The whole row bound is independent of the exponent l. -/
theorem row_bound (h : Rates m t v) (hz : 0 ≤ z) (hu : z ≤ 1)
    (l : ℕ) (i : Fin (m+1)) :
    (∑ j, (Y m t v z ^ l) i j) ≤ exp (2*z*(∑ k ∈ range m, cost t v k)) := by
  let E := exp (2*z*(∑ k ∈ range m, cost t v k))
  let f : Fin (m+1) → ℝ := fun j => weight t v z j.val
  have hp : 0 < E := exp_pos _
  have H (l : ℕ) (i : Fin (m+1)) :
      ((Y m t v z ^ l) *ᵥ (fun _ => 1)) i ≤ E * f i := by
    induction l generalizing i with
    | zero =>
      rw [pow_zero, one_mulVec]
      have a := (h.interval hz hu i.val (by omega)).1
      rw [exp_neg] at a
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hp).mp a
    | succ l ih =>
      rw [pow_succ', ← mulVec_mulVec]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.super hz hu i) hp.le)
      change (∑ j, Y m t v z i j * ((Y m t v z ^ l) *ᵥ (fun _ => 1)) j) ≤ E * (∑ j, Y m t v z i j * f j)
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_left_comm E]
      exact mul_le_mul_of_nonneg_left (ih j) (h.entry hz i j)
  have a := (H l i).trans (mul_le_of_le_one_right hp.le (h.interval hz hu i (by omega)).2)
  simpa [mulVec_apply, dotProduct, E] using a

/-- Conjugation by positive diagonal weights, without division. -/
lemma conjugate {d : ℕ} {A B : Mat d} {w : Fin d → ℝ} {c : ℝ}
    (step : ∀ i j, B i j * w j = c * w i * A i j)
    (l : ℕ) (i j : Fin d) : (B^l) i j * w j = c^l * w i * (A^l) i j := by
  induction l generalizing i with
  | zero => by_cases e : i = j <;> simp [e]
  | succ l ih =>
    rw [pow_succ', pow_succ' A, pow_succ' c, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_assoc, ih]
    calc
      _ = (B i k * w k) * (c^l * (A^l) k j) := by ring
      _ = _ := by rw [step]; ring

theorem lag (hz : 0 < z) (l : ℕ) (i j : Fin (m+1)) (hj : j.val ≤ l + i.val) :
    (Y m t v z ^ l) i j =
      z^(l+i.val-j.val) * (Y m t v 1 ^ l) i j := by
  have step (a b : Fin (m+1)) :
      Y m t v z a b * z^b.val = z * z^a.val * Y m t v 1 a b := by
    simp only [Y, of_apply, add_mul, mul_add]
    congr 1
    · congr 1
      · split_ifs with ha he
        · subst b; simp [pow_succ']
        all_goals ring
      · split
        · subst b; ring
        · ring
    · split_ifs with ha he
      · subst b
        rw [show z^a.val = z^(a.val-1)*z by rw [← pow_succ, Nat.sub_add_cancel ha]]
        ring
      all_goals ring
  apply mul_right_cancel₀ (pow_ne_zero j.val hz.ne')
  rw [conjugate (w := fun k => z^k.val) step, ← pow_add, mul_right_comm
    (z^(l+i.val-j.val)), ← pow_add, Nat.sub_add_cancel hj]


/-- Undo the diagonal conjugation. For a cumulative product G, the up
entry at k is G(k+1)/G(k). -/
def T (m : ℕ) (t v G : ℕ → ℝ) : Mat (m+1) :=
  Matrix.of fun i j => Y m t v 1 i j * G j.val / G i.val

variable {G : ℕ → ℝ}

lemma endpoint (hg : ∀ i ≤ m, 0 < G i) (i j : Fin (m+1)) :
    (T m t v G ^ m) i j / G m =
      (Y m t v 1 ^ m) i j * (G j.val / (G i.val * G m)) := by
  have step (a b : Fin (m+1)) :
      Y m t v 1 a b * G b.val = 1 * G a.val * T m t v G a b := by
    simp only [one_mul, T, of_apply]
    rw [mul_div_cancel₀ _ (hg a (by omega)).ne']
  have e := conjugate (w := fun a => G a.val) step m i j
  rw [one_pow, one_mul] at e
  have hi := hg i (by omega)
  have hm := hg m le_rfl
  field_simp
  rw [mul_comm, e]

lemma power_nonneg (h : Rates m t v) (l : ℕ) (i j : Fin (m+1)) :
    0 ≤ (Y m t v 1 ^ l) i j := by
  induction l generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> simp
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.entry zero_le_one i k) (ih k)

/-- Bound all endpoints at once by a geometric term and a constant tail. -/
theorem two_scales (h : Rates m t v) (hg : ∀ i ≤ m, 0 < G i)
    (hz : 0 < z) (hu : z ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : Fin (m+1))
    (env : ∀ j : Fin (m+1), G j.val / (G i.val * G m) ≤ a * z^(m+i.val-j.val) + b) :
    (∑ j, (T m t v G ^ m) i j) / G m ≤
      a * exp (2*z*(∑ k ∈ range m, cost t v k)) +
      b * exp (2*(∑ k ∈ range m, cost t v k)) := by
  have h1 := row_bound h zero_le_one le_rfl m i
  rw [mul_one] at h1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (row_bound h hz.le hu m i) ha)
    (mul_le_mul_of_nonneg_left h1 hb))
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [endpoint hg, lag hz m i j (by omega)]
  exact (mul_le_mul_of_nonneg_left (env j) (power_nonneg h m i j)).trans_eq (by ring)

end Gram.Transfer
