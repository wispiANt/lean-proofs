module

public import FixedProof.Packets.Packet
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Estimates in one packet

`a` is a function of an observation of some rows (`Adm`), `ψ` a function of the letter of another row `i`. For centred `ψ`
the correlation is at most `3/4` (`corr`). A change of the times by `h` changes it by `O(h)` (`change`), with a constant that
does not see that `a` may be large on rare events.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Packets

variable {r N : ℕ} [NeZero r]

/-- The standing assumptions on one packet: `a` bounds the scores, and the total probability of a swap is small. -/
structure Small (r N : ℕ) [NeZero r] (η a : ℝ) (v : Fin r → ℝ) : Prop where
  hr : 3 ≤ r
  hη : 0 ≤ η
  hv : ∑ j, v j = 0
  ha : ∀ j, |v j| ≤ a
  hκ : 4 * r * η * N * a * (2 * r.factorial) ≤ 1 / 100

/-- `a` depends on an observation that identifies the swaps at the edges in `E`, and does not see the rows `i`, `l`. -/
structure Adm (E : Finset (Fin r)) (i l : Fin r) (a : Out r N → ℂ) : Prop where
  ne : i ≠ l
  edge : ∀ e ∈ E, e ≠ i ∧ e + 1 ≠ i ∧ e ≠ l ∧ e + 1 ≠ l
  out : ∀ π (q : Fin r × Slot N), q.1 ∉ E → ∃ π', a (π, some q) = a (π', none)
  inv_none : ∀ π, a (π * Equiv.swap i l, none) = a (π, none)
  inv_some : ∀ π (q : Fin r × Slot N), q.1 ∈ E → a (π * Equiv.swap i l, some q) = a (π, some q)

/-- the law of a letter read with time difference `y` -/
noncomputable def law (η : ℝ) (v : Fin r → ℝ) (y : ℤ) (j : Fin r) : ℝ := (1 - η * y * v j) / r

/-- norm of a function of the outcome -/
noncomputable def nA (η : ℝ) (v : Fin r → ℝ) (a : Out r N → ℂ) : ℝ := √(∑ ω, wt η v ω * ‖a ω‖ ^ 2)

/-- norm of a function of the letter -/
noncomputable def nB (η : ℝ) (v : Fin r → ℝ) (y : ℤ) (ψ : Fin r → ℂ) : ℝ := √(∑ j, law η v y j * ‖ψ j‖ ^ 2)

lemma nA_nonneg (η : ℝ) (v : Fin r → ℝ) (a : Out r N → ℂ) : 0 ≤ nA η v a := Real.sqrt_nonneg _
lemma nB_nonneg (η : ℝ) (v : Fin r → ℝ) (y : ℤ) (ψ : Fin r → ℂ) : 0 ≤ nB η v y ψ := Real.sqrt_nonneg _

namespace Small

variable {η a : ℝ} {v : Fin r → ℝ} (h : Small r N η a v)
include h

lemma a_nonneg : 0 ≤ a := (abs_nonneg _).trans (h.ha 0)

lemma fact_ge : (6 : ℝ) ≤ r.factorial := by
  have := Nat.factorial_le h.hr
  exact_mod_cast this

lemma r_ge : (3 : ℝ) ≤ r := by exact_mod_cast h.hr

lemma κ_nonneg : 0 ≤ 4 * r * η * N * a := by
  have := h.a_nonneg; have := h.hη; positivity

lemma κ_le : 4 * r * η * N * a ≤ 1 / 1200 := by
  have h1 := h.hκ; have h2 := h.fact_ge; have h3 := h.κ_nonneg
  nlinarith

lemma total_le' (π : Equiv.Perm (Fin r)) : total N η v π ≤ 4 * r * η * N * a :=
  total_le (by have := h.hr; omega) h.hη h.ha π

lemma total_le_one (π : Equiv.Perm (Fin r)) : total N η v π ≤ 1 := by
  have := h.total_le' π; have := h.κ_le; linarith

lemma wt_nonneg (ω : Out r N) : 0 ≤ wt η v ω :=
  Packets.wt_nonneg (by have := h.hr; omega) h.hη h.total_le_one ω

lemma nA_sq (f : Out r N → ℂ) : nA η v f ^ 2 = ∑ ω, wt η v ω * ‖f ω‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun ω _ => mul_nonneg (h.wt_nonneg ω) (sq_nonneg _))

lemma drift_le {y : ℤ} (hy : |y| ≤ 2 * N) (j : Fin r) : |η * y * v j| ≤ 4 * r * η * N * a := by
  rw [abs_mul, abs_mul, abs_of_nonneg h.hη]
  have h1 : |(y : ℝ)| ≤ 2 * N := by exact_mod_cast hy
  have h2 := h.r_ge
  calc η * |(y : ℝ)| * |v j| ≤ η * (2 * N) * a :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 h.hη) (h.ha j) (abs_nonneg _) (by have := h.hη; positivity)
    _ ≤ 4 * r * η * N * a := by
        have : 0 ≤ η * N * a := by have := h.hη; have := h.a_nonneg; positivity
        nlinarith

lemma law_ge {y : ℤ} (hy : |y| ≤ 2 * N) (j : Fin r) : (1 - 4 * r * η * N * a) / r ≤ law η v y j := by
  have := (abs_le.1 (h.drift_le hy j)).2
  unfold law
  have h2 := h.r_ge
  gcongr

lemma law_pos {y : ℤ} (hy : |y| ≤ 2 * N) (j : Fin r) : 0 < law η v y j :=
  lt_of_lt_of_le (div_pos (by linarith [h.κ_le]) (by linarith [h.r_ge])) (h.law_ge hy j)

lemma law_sum (y : ℤ) : ∑ j, law η v y j = 1 := by
  have : (r : ℝ) ≠ 0 := by linarith [h.r_ge]
  simp only [law, ← sum_div, sum_sub_distrib, ← mul_sum, h.hv]
  simp [this]

lemma nB_sq {y : ℤ} (hy : |y| ≤ 2 * N) (ψ : Fin r → ℂ) : nB η v y ψ ^ 2 = ∑ j, law η v y j * ‖ψ j‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun j _ => mul_nonneg (h.law_pos hy j).le (sq_nonneg _))

/-- a function of the letter is bounded by its norm -/
lemma le_nB {y : ℤ} (hy : |y| ≤ 2 * N) (ψ : Fin r → ℂ) (j : Fin r) :
    ‖ψ j‖ ≤ √(2 * r.factorial) * nB η v y ψ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity [nB_nonneg η v y ψ]) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), h.nB_sq hy]
  have h1 := single_le_sum (f := fun j => law η v y j * ‖ψ j‖ ^ 2)
    (fun j _ => mul_nonneg (h.law_pos hy j).le (sq_nonneg _)) (mem_univ j)
  have h2 := h.law_ge hy j
  have h3 : 1 / (2 * (r.factorial : ℝ)) ≤ law η v y j := by
    refine le_trans ?_ h2
    have h4 : (r : ℝ) ≤ r.factorial := by exact_mod_cast r.self_le_factorial
    have h5 := h.r_ge
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [h.κ_le]
  have h6 : ‖ψ j‖ ^ 2 = 2 * r.factorial * (1 / (2 * (r.factorial : ℝ)) * ‖ψ j‖ ^ 2) := by
    have := h.fact_ge; field_simp
  rw [h6]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

lemma none_le_nA (f : Out r N → ℂ) (π : Equiv.Perm (Fin r)) : ‖f (π, none)‖ ≤ √(2 * r.factorial) * nA η v f := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity [nA_nonneg η v f]) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), h.nA_sq]
  have h1 := single_le_sum (f := fun ω => wt η v ω * ‖f ω‖ ^ 2)
    (fun j _ => mul_nonneg (h.wt_nonneg j) (sq_nonneg _)) (mem_univ (π, none))
  have h3 : 1 / (2 * (r.factorial : ℝ)) ≤ wt (N := N) η v (π, none) := by
    have := h.total_le' π; have := h.κ_le; have := h.fact_ge
    simp only [wt]
    rw [show 1 / (2 * (r.factorial : ℝ)) = (r.factorial : ℝ)⁻¹ * (1 / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : ‖f (π, none)‖ ^ 2 = 2 * r.factorial * (1 / (2 * (r.factorial : ℝ)) * ‖f (π, none)‖ ^ 2) := by
    have := h.fact_ge; field_simp
  rw [h6]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- a sum over the outcomes with a swap -/
lemma sum_some_le {F : Out r N → ℂ} {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ π, F (π, none) = 0) (h1 : ∀ π q, ‖F (π, some q)‖ ≤ B) :
    ‖∑ ω, wt η v ω • F ω‖ ≤ 4 * r * η * N * a * B := by
  rw [sum_wt, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hf : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  rw [inv_mul_le_iff₀ hf]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (4 * r * η * N * a * B) fun π _ => ?_).trans ?_)
  · rw [h0, smul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    have hr1 : 1 ≤ r := by have := h.hr; omega
    calc ∑ q : Fin r × Slot N, ‖(η * rate v π q.1 q.2) • F (π, some q)‖
        ≤ ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) * B := sum_le_sum fun q _ => by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h.hη (rate_nonneg hr1 _ _ _ _))]
          exact mul_le_mul_of_nonneg_left (h1 π q) (mul_nonneg h.hη (rate_nonneg hr1 _ _ _ _))
      _ = total N η v π * B := by rw [total, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.total_le' π) hB
  · simp [Fintype.card_perm]

end Small

/-- Jensen for a square -/
lemma norm_sq_sum_le {κ : Type*} (s : Finset κ) {p : κ → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1) (z : κ → ℂ) :
    ‖∑ i ∈ s, p i • z i‖ ^ 2 ≤ ∑ i ∈ s, p i * ‖z i‖ ^ 2 := by
  have h2 : ‖∑ i ∈ s, p i • z i‖ ≤ ∑ i ∈ s, p i * ‖z i‖ := (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
    rw [norm_smul, Real.norm_of_nonneg (hp i hi)])
  have h3 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => p i * ‖z i‖) (f := p) (g := fun i => p i * ‖z i‖ ^ 2)
    hp (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  rw [h1, one_mul] at h3
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

/-- Cauchy–Schwarz for an average over placements -/
lemma cs_perm (f g : Equiv.Perm (Fin r) → ℂ) :
    ‖(r.factorial : ℝ)⁻¹ • ∑ π, f π * g π‖ ≤
      √((r.factorial : ℝ)⁻¹ * ∑ π, ‖f π‖ ^ 2) * √((r.factorial : ℝ)⁻¹ * ∑ π, ‖g π‖ ^ 2) := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖∑ π, f π * g π‖ ≤ ∑ π, ‖f π‖ * ‖g π‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul_le _ _))
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun π => ‖f π‖) (fun π => ‖g π‖)
  rw [mul_pow]
  calc ((r.factorial : ℝ)⁻¹) ^ 2 * ‖∑ π, f π * g π‖ ^ 2
      ≤ ((r.factorial : ℝ)⁻¹) ^ 2 * ((∑ π, ‖f π‖ ^ 2) * ∑ π, ‖g π‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2) (by positivity)
    _ = _ := by ring

/-- two rows of a placement and a nearly centred function -/
lemma two_rows (hr : 3 ≤ r) {i l : Fin r} (hil : i ≠ l) (ψ : Fin r → ℂ) :
    (r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), ‖ψ (π i) + ψ (π l)‖ ^ 2 ≤
      2 / r * ∑ j, ‖ψ j‖ ^ 2 + 2 / (r * (r - 1)) * ‖∑ j, ψ j‖ ^ 2 := by
  have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [sum_perm_two (by omega) hil fun j l => ‖ψ j + ψ l‖ ^ 2]
  have e1 : ∀ j l, ‖ψ j + ψ l‖ ^ 2 = ‖ψ j‖ ^ 2 + ‖ψ l‖ ^ 2 + 2 * (ψ j * (starRingEnd ℂ) (ψ l)).re := by
    intro j l
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have e2 : ∑ j, ∑ l, ‖ψ j + ψ l‖ ^ 2 = 2 * r * ∑ j, ‖ψ j‖ ^ 2 + 2 * ‖∑ j, ψ j‖ ^ 2 := by
    simp only [e1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have : ∑ j, ∑ l, (ψ j * (starRingEnd ℂ) (ψ l)).re = ‖∑ j, ψ j‖ ^ 2 := by
      simp only [← Complex.re_sum, ← mul_sum, ← sum_mul, ← map_sum]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [this]; ring
  have e3 : ∑ j, ‖ψ j + ψ j‖ ^ 2 = 4 * ∑ j, ‖ψ j‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [← two_mul, norm_mul, mul_pow]; norm_num
  rw [e2, e3, ← mul_assoc]
  have h4 : (0 : ℝ) < r - 1 := by linarith
  have h5 : 0 ≤ ∑ j, ‖ψ j‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h6 : 2 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2 + 2 / (r * (r - 1)) * ‖∑ j, ψ j‖ ^ 2 -
      (r.factorial : ℝ)⁻¹ * ((r.factorial : ℝ) / (r * (r - 1))) *
        (2 * r * ∑ j, ‖ψ j‖ ^ 2 + 2 * ‖∑ j, ψ j‖ ^ 2 - 4 * ∑ j, ‖ψ j‖ ^ 2) =
      2 / (r * (r - 1)) * ∑ j, ‖ψ j‖ ^ 2 := by field_simp; ring
  have : 0 ≤ 2 / ((r : ℝ) * (r - 1)) * ∑ j, ‖ψ j‖ ^ 2 := by positivity
  linarith

section
variable {η a : ℝ} {v : Fin r → ℝ} {E : Finset (Fin r)} {i l : Fin r} {f : Out r N → ℂ}

lemma Adm.le_nA (h : Small r N η a v) (hf : Adm E i l f) (π : Equiv.Perm (Fin r)) {q : Fin r × Slot N} (hq : q.1 ∉ E) :
    ‖f (π, some q)‖ ≤ √(2 * r.factorial) * nA η v f := by
  obtain ⟨π', e⟩ := hf.out π q hq
  rw [e]; exact h.none_le_nA f π'

/-- **Correlation** of an observation with the letter of another row. -/
theorem corr (h : Small r N η a v) (hf : Adm E i l f) {x y : ℤ} (hxy : |y - x| ≤ 2 * N) {ψ : Fin r → ℂ}
    (hψ : ∑ j, law η v (y - x) j • ψ j = 0) :
    ‖∑ ω, wt η v ω • (f ω * ψ (rd i x y ω))‖ ≤ 3 / 4 * (nA η v f * nB η v (y - x) ψ) := by
  set κ := 4 * r * η * N * a with hκ
  set K : ℝ := 2 * r.factorial with hK
  set A := nA η v f with hA
  set B := nB η v (y - x) ψ with hB
  have hA0 : 0 ≤ A := nA_nonneg _ _ _
  have hB0 : 0 ≤ B := nB_nonneg _ _ _ _
  have hκ0 : 0 ≤ κ := h.κ_nonneg
  have hκ1 : κ ≤ 1 / 1200 := h.κ_le
  have hκK : κ * K ≤ 1 / 100 := h.hκ
  have hK0 : 0 ≤ K := by positivity
  have hr3 := h.r_ge
  have hr1 : 1 ≤ r := by have := h.hr; omega
  have hfac : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  have hKK : √K * √K = K := Real.mul_self_sqrt hK0
  -- replace the outcome by the one without outer swap
  set f0 : Out r N → ℂ := fun ω => match ω.2 with
    | none => f (ω.1, none)
    | some q => if q.1 ∈ E then f (ω.1, some q) else f (ω.1, none) with hf0
  have s1 : ‖∑ ω, wt η v ω • (f ω * ψ (rd i x y ω)) - ∑ ω, wt η v ω • (f0 ω * ψ (ω.1 i))‖ ≤ κ * (2 * K * (A * B)) := by
    rw [← sum_sub_distrib]
    simp only [← smul_sub]
    refine h.sum_some_le (by positivity) (fun π => by simp [hf0]) fun π q => ?_
    by_cases hq : q.1 ∈ E
    · obtain ⟨h1, h2, -, -⟩ := hf.edge _ hq
      simp only [hf0, rd_some, hq, h1, h2, false_and, ite_false, ite_true, sub_self, norm_zero]
      positivity
    · simp only [hf0, hq, ite_false]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have b1 := hf.le_nA h π hq
      have b2 := h.none_le_nA f π
      have b3 := h.le_nB hxy ψ
      have c1 := mul_le_mul b1 (b3 (rd i x y (π, some q))) (norm_nonneg _) (by positivity)
      have c2 := mul_le_mul b2 (b3 (π i)) (norm_nonneg _) (by positivity)
      have c3 : √K * A * (√K * B) = K * (A * B) := by linear_combination (A * B) * hKK
      rw [← hK, ← hA, ← hB, c3] at c1 c2
      linarith
  -- average over the swap
  set G : Equiv.Perm (Fin r) → ℂ := fun π => (1 - total N η v π) • f0 (π, none) +
    ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) • f0 (π, some q) with hG
  have s2 : ∑ ω, wt η v ω • (f0 ω * ψ (ω.1 i)) = (r.factorial : ℝ)⁻¹ • ∑ π, G π * ψ (π i) := by
    rw [sum_wt]
    congr 1
    refine sum_congr rfl fun π _ => ?_
    rw [hG]; simp only [add_mul, sum_mul, smul_mul_assoc]
  have G' : ∀ π, G π = f (π, none) + ∑ q : Fin r × Slot N,
      if q.1 ∈ E then (η * rate v π q.1 q.2) • (f (π, some q) - f (π, none)) else 0 := by
    intro π
    have e1 : ∀ q : Fin r × Slot N, (η * rate v π q.1 q.2) • f0 (π, some q) =
        (η * rate v π q.1 q.2) • f (π, none) +
          if q.1 ∈ E then (η * rate v π q.1 q.2) • (f (π, some q) - f (π, none)) else 0 := by
      intro q
      by_cases hq : q.1 ∈ E
      · simp only [hf0, hq, ite_true, smul_sub]; ring
      · simp only [hf0, hq, ite_false, add_zero]
    rw [hG]
    simp only [e1, sum_add_distrib, ← sum_smul]
    rw [← total, ← add_assoc, ← add_smul]
    simp [hf0]
  have hil := hf.ne
  have s3 : ∀ π, G (π * Equiv.swap i l) = G π := by
    intro π
    rw [G', G', hf.inv_none]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q.1 ∈ E
    · obtain ⟨h1, h2, h3, h4⟩ := hf.edge _ hq
      have : rate v (π * Equiv.swap i l) q.1 q.2 = rate v π q.1 q.2 := by
        unfold rate
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3,
          Equiv.swap_apply_of_ne_of_ne h2 h4]
      simp only [hq, ite_true, this, hf.inv_some π q hq]
    · simp only [hq, ite_false]
  have s4 : ∑ π, G π * ψ (π i) = ∑ π, G π * ((1 / 2 : ℂ) * (ψ (π i) + ψ (π l))) := by
    have : ∑ π, G π * ψ (π i) = ∑ π, G π * ψ (π l) := by
      refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i l)) _ _ fun π => ?_
      simp [s3]
    have e2 : ∑ π, G π * ((1 / 2 : ℂ) * (ψ (π i) + ψ (π l))) =
        1 / 2 * (∑ π, G π * ψ (π i) + ∑ π, G π * ψ (π l)) := by
      rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e2, ← this]; ring
  have s5 : (r.factorial : ℝ)⁻¹ * ∑ π, ‖G π‖ ^ 2 ≤ (1 + κ * K) * A ^ 2 := by
    have j1 : ∀ π, ‖G π‖ ^ 2 ≤ (1 - total N η v π) * ‖f0 (π, none)‖ ^ 2 +
        ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) * ‖f0 (π, some q)‖ ^ 2 := by
      intro π
      have := norm_sq_sum_le (univ : Finset (Option (Fin r × Slot N)))
        (p := fun o => match o with | none => 1 - total N η v π | some q => η * rate v π q.1 q.2)
        (by rintro (_ | q) _
            · exact sub_nonneg.2 (h.total_le_one π)
            · exact mul_nonneg h.hη (rate_nonneg hr1 _ _ _ _))
        (by rw [Fintype.sum_option]; simp [total]) (fun o => f0 (π, o))
      rw [Fintype.sum_option, Fintype.sum_option] at this
      exact this
    have j2 : (r.factorial : ℝ)⁻¹ * ∑ π, ‖G π‖ ^ 2 ≤ ∑ ω, wt η v ω * ‖f0 ω‖ ^ 2 := by
      have := sum_wt (N := N) η v fun ω => ‖f0 ω‖ ^ 2
      simp only [smul_eq_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => j1 π) (by positivity)
    refine j2.trans ?_
    have j3 : ∀ ω, wt η v ω * ‖f0 ω‖ ^ 2 ≤ wt η v ω * ‖f ω‖ ^ 2 + wt η v ω * (if ω.2 = none then 0 else K * A ^ 2) := by
      intro ω
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.wt_nonneg ω)
      obtain ⟨π, _ | q⟩ := ω
      · simp [hf0]
      · by_cases hq : q.1 ∈ E
        · simp only [hf0, hq, ite_true]
          simp only [reduceCtorEq, ite_false]
          have : 0 ≤ K * A ^ 2 := by positivity
          linarith
        · simp only [hf0, hq, ite_false, reduceCtorEq]
          have := pow_le_pow_left₀ (norm_nonneg _) (h.none_le_nA f π) 2
          rw [mul_pow, Real.sq_sqrt hK0] at this
          nlinarith [sq_nonneg ‖f (π, some q)‖]
    refine (sum_le_sum fun ω _ => j3 ω).trans ?_
    rw [sum_add_distrib, ← h.nA_sq, ← hA]
    have j4 := h.sum_some_le (F := fun ω => ((if ω.2 = none then 0 else K * A ^ 2 : ℝ) : ℂ)) (B := K * A ^ 2)
      (by positivity) (fun π => by simp) (fun π q => by
        simp only [reduceCtorEq, ite_false, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)])
    have j5 : ∑ ω : Out r N, wt η v ω • ((if ω.2 = none then 0 else K * A ^ 2 : ℝ) : ℂ) =
        ((∑ ω : Out r N, wt η v ω * (if ω.2 = none then 0 else K * A ^ 2) : ℝ) : ℂ) := by
      push_cast; exact sum_congr rfl fun ω _ => by rw [Complex.real_smul]
    rw [j5, Complex.norm_real] at j4
    have := (le_abs_self _).trans j4
    rw [← hκ] at this
    linarith
  have s6 : (r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), ‖(1 / 2 : ℂ) * (ψ (π i) + ψ (π l))‖ ^ 2 ≤
      (1 / 2 * (1 + 2 * κ) + κ ^ 2 * K) * B ^ 2 := by
    have t1 := two_rows h.hr hil ψ
    have t2 : (r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), ‖(1 / 2 : ℂ) * (ψ (π i) + ψ (π l))‖ ^ 2 =
        1 / 4 * ((r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), ‖ψ (π i) + ψ (π l)‖ ^ 2) := by
      rw [mul_left_comm, mul_sum (a := (1 / 4 : ℝ))]
      congr 1
      refine sum_congr rfl fun π _ => ?_
      rw [norm_mul, mul_pow]; norm_num
    rw [t2]
    have t3 : 1 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2 ≤ (1 + 2 * κ) * B ^ 2 := by
      have : (1 - κ) * (1 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2) ≤ B ^ 2 := by
        rw [hB, h.nB_sq hxy, mul_sum, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have := h.law_ge hxy j
        calc (1 - κ) * (1 / (r : ℝ) * ‖ψ j‖ ^ 2) = (1 - κ) / r * ‖ψ j‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have h0 : 0 ≤ 1 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2 := by positivity
      nlinarith [mul_nonneg hκ0 h0]
    have t4 : ‖∑ j, ψ j‖ ≤ r * κ * (√K * B) := by
      have e : ∑ j, ψ j = ∑ j, ((η * ((y - x : ℤ) : ℝ) * v j : ℝ) : ℂ) * ψ j := by
        have : (r : ℂ) * ∑ j, law η v (y - x) j • ψ j = ∑ j, ψ j - ∑ j, ((η * ((y - x : ℤ) : ℝ) * v j : ℝ) : ℂ) * ψ j := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
          rw [law, Complex.real_smul]; push_cast; field_simp
        rw [hψ, mul_zero] at this
        exact (sub_eq_zero.1 this.symm)
      rw [e]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (κ * (√K * B)) fun j _ => ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (h.drift_le hxy j) (h.le_nB hxy ψ j) (norm_nonneg _) hκ0
      · simp [mul_assoc]
    have t5 : 2 / ((r : ℝ) * (r - 1)) * ‖∑ j, ψ j‖ ^ 2 ≤ 3 * κ ^ 2 * K * B ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) t4 2
      rw [show (r * κ * (√K * B)) ^ 2 = r ^ 2 * κ ^ 2 * ((√K) ^ 2) * B ^ 2 by ring, Real.sq_sqrt hK0] at this
      have hr4 : (0 : ℝ) < r - 1 := by linarith
      calc 2 / ((r : ℝ) * (r - 1)) * ‖∑ j, ψ j‖ ^ 2 ≤ 2 / ((r : ℝ) * (r - 1)) * (r ^ 2 * κ ^ 2 * K * B ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * r / (r - 1) * (κ ^ 2 * K * B ^ 2) := by field_simp
        _ ≤ 3 * (κ ^ 2 * K * B ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hr4]; linarith
        _ = _ := by ring
    have t6 : 2 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2 = 2 * (1 / (r : ℝ) * ∑ j, ‖ψ j‖ ^ 2) := by ring
    have : 0 ≤ κ ^ 2 * K * B ^ 2 := by positivity
    rw [t6] at t1
    nlinarith
  have s7 : ‖∑ ω, wt η v ω • (f0 ω * ψ (ω.1 i))‖ ≤ 73 / 100 * (A * B) := by
    rw [s2, s4]
    refine (cs_perm _ _).trans ?_
    have u1 := Real.sqrt_le_sqrt s5
    have u2 := Real.sqrt_le_sqrt s6
    refine (mul_le_mul u1 u2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have u3 : (1 + κ * K) * (1 / 2 * (1 + 2 * κ) + κ ^ 2 * K) ≤ (73 / 100) ^ 2 := by
      have : κ ^ 2 * K ≤ 1 / 1200 * (1 / 100) := by
        rw [sq, mul_assoc]; exact mul_le_mul hκ1 hκK (by positivity) (by norm_num)
      have : 0 ≤ κ ^ 2 * K := by positivity
      have : 0 ≤ κ * K := by positivity
      nlinarith
    calc (1 + κ * K) * A ^ 2 * ((1 / 2 * (1 + 2 * κ) + κ ^ 2 * K) * B ^ 2)
        = ((1 + κ * K) * (1 / 2 * (1 + 2 * κ) + κ ^ 2 * K)) * (A * B) ^ 2 := by ring
      _ ≤ (73 / 100) ^ 2 * (A * B) ^ 2 := mul_le_mul_of_nonneg_right u3 (sq_nonneg _)
      _ = _ := by ring
  have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
  calc ‖∑ ω, wt η v ω • (f ω * ψ (rd i x y ω))‖
      ≤ ‖∑ ω, wt η v ω • (f0 ω * ψ (ω.1 i))‖ + κ * (2 * K * (A * B)) := by
        have := norm_sub_norm_le (∑ ω, wt η v ω • (f ω * ψ (rd i x y ω))) (∑ ω, wt η v ω • (f0 ω * ψ (ω.1 i)))
        linarith
    _ ≤ 73 / 100 * (A * B) + 2 / 100 * (A * B) := by
        have : κ * (2 * K * (A * B)) = 2 * (κ * K) * (A * B) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right hκK hAB
        linarith
    _ = _ := by ring

/-- the number of slots seen by only one of two times -/
lemma card_sees (x x' : ℤ) : ((univ : Finset (Slot N)).filter fun s : Slot N => ¬(Sees x s ↔ Sees x' s)).card ≤ (x - x').natAbs := by
  have h1 : (((univ : Finset (Slot N)).filter fun s : Slot N => ¬(Sees x s ↔ Sees x' s)).map
      (Function.Embedding.subtype _)) ⊆ Ico (min x x') (max x x') := by
    intro s hs
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hs
    obtain ⟨t, h2, rfl⟩ := hs
    unfold Sees at h2
    rw [mem_Ico]; omega
  have := card_le_card h1
  rw [card_map, Int.card_Ico] at this
  omega

/-- **A change of the times** changes a correlation by the probability of a swap in between. -/
theorem change (h : Small r N η a v) (hf : Adm E i l f) {x y x' y' : ℤ} (hxy : |y - x| ≤ 2 * N) (ψ : Fin r → ℂ)
    {U : Out r N → ℂ} {u : ℝ} (hu : 0 ≤ u) (hU : ∀ ω, ‖U ω‖ ≤ u) :
    ‖∑ ω, wt η v ω • (U ω * f ω * (ψ (rd i x' y' ω) - ψ (rd i x y ω)))‖ ≤
      8 * r.factorial * a * η * ((x - x').natAbs + (y - y').natAbs) * u * (nA η v f * nB η v (y - x) ψ) := by
  set K : ℝ := 2 * r.factorial with hK
  set A := nA η v f with hA
  set B := nB η v (y - x) ψ with hB
  have hA0 : 0 ≤ A := nA_nonneg _ _ _
  have hB0 : 0 ≤ B := nB_nonneg _ _ _ _
  have hK0 : 0 ≤ K := by positivity
  have hKK : √K * √K = K := Real.mul_self_sqrt hK0
  have ha0 := h.a_nonneg
  have hη := h.hη
  have hr1 : 1 ≤ r := by have := h.hr; omega
  have hfac : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  set T : Finset (Fin r × Slot N) := univ.filter fun q =>
    (q.1 = i ∧ ¬(Sees y q.2 ↔ Sees y' q.2)) ∨ (q.1 + 1 = i ∧ ¬(Sees x q.2 ↔ Sees x' q.2)) with hT
  have cT : (T.card : ℝ) ≤ (x - x').natAbs + (y - y').natAbs := by
    have : T ⊆ ({i} ×ˢ univ.filter fun s : Slot N => ¬(Sees y s ↔ Sees y' s)) ∪
        ({i - 1} ×ˢ univ.filter fun s : Slot N => ¬(Sees x s ↔ Sees x' s)) := by
      intro q hq
      simp only [hT, mem_filter, mem_univ, true_and] at hq
      simp only [mem_union, mem_product, mem_singleton, mem_filter, mem_univ, true_and]
      rcases hq with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by rw [← h1, add_sub_cancel_right], h2⟩
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_product, card_product, card_singleton, card_singleton, one_mul, one_mul] at this
    have h1 := card_sees (N := N) x x'
    have h2 := card_sees (N := N) y y'
    exact_mod_cast (by omega : T.card ≤ (x - x').natAbs + (y - y').natAbs)
  rw [sum_wt, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hfac]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _
    (T.card * (η * (2 * a) * (u * (2 * K * (A * B))))) fun π _ => ?_).trans ?_)
  · simp only [rd_none, sub_self, mul_zero, smul_zero, zero_add]
    rw [← sum_filter_add_sum_filter_not univ (fun q => q ∈ T)]
    have z : ∑ q ∈ univ.filter (fun q => q ∉ T), (η * rate v π q.1 q.2) • (U (π, some q) * f (π, some q) *
        (ψ (rd i x' y' (π, some q)) - ψ (rd i x y (π, some q)))) = 0 := by
      refine sum_eq_zero fun q hq => ?_
      have h1 := (mem_filter.1 hq).2
      simp only [hT, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at h1
      have : rd i x' y' (π, some q) = rd i x y (π, some q) := by
        rw [rd_some, rd_some]
        by_cases e1 : q.1 = i
        · simp only [e1, true_and, ← h1.1 e1]
          by_cases e2 : i + 1 = i
          · have := h1.2 (by rw [e1, e2]); simp only [e2, true_and, ← this]
          · simp only [e2, false_and, ite_false]
        · by_cases e2 : q.1 + 1 = i
          · simp only [e1, false_and, ite_false, e2, true_and, ← h1.2 e2]
          · simp only [e1, e2, false_and, ite_false]
      rw [this, sub_self, mul_zero, smul_zero]
    rw [z, add_zero, show univ.filter (fun q => q ∈ T) = T by ext; simp]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun q hq => ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
    have hqE : q.1 ∉ E := by
      intro hE
      obtain ⟨h1, h2, -, -⟩ := hf.edge _ hE
      simp only [hT, mem_filter, mem_univ, true_and, h1, h2, false_and, or_self] at hq
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hη (rate_nonneg hr1 _ _ _ _))]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (rate_le hr1 h.ha _ _ _) hη) ?_ (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul (hU _) ?_ (by positivity) hu
    have b1 := hf.le_nA h π hqE
    have b3 := h.le_nB hxy ψ
    have b4 : ‖ψ (rd i x' y' (π, some q)) - ψ (rd i x y (π, some q))‖ ≤ 2 * (√K * B) :=
      (norm_sub_le _ _).trans (by linarith [b3 (rd i x' y' (π, some q)), b3 (rd i x y (π, some q))])
    refine (mul_le_mul b1 b4 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    linear_combination 2 * (A * B) * hKK
  · rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hfac.le
    have : 0 ≤ η * (2 * a) * (u * (2 * K * (A * B))) := by positivity
    refine (mul_le_mul_of_nonneg_right cT this).trans (le_of_eq ?_)
    rw [hK]; ring

end

end Packets
