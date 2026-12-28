module

public import FixedProof.Packets.Compare
public import FixedProof.Packets.Obs

@[expose] public section

/-!
# Two rows read at different times against their words at time zero

`pairCompare`: the correlation of functions of two different rows, read at `(0, y)` and `(0, z)`, agrees up to
`O(τ η (|y| + |z|))` with the correlation of their conditional means given the words at time `0`.
-/

open Finset LastTools

set_option linter.unusedSectionVars false

namespace Packets

variable {r N : ℕ} [NeZero r]

section one
variable {η a : ℝ} {v : Fin r → ℝ}

/-- transition of row `i` from time `0` to `(0, y)` -/
noncomputable def tr (N : ℕ) (η : ℝ) (v : Fin r → ℝ) (i : Fin r) (y : ℤ) (l j : Fin r) : ℝ :=
  r * ∑ ω : Out r N, if ω.1 i = l ∧ rd i 0 y ω = j then wt η v ω else 0

/-- conditional mean in one packet -/
noncomputable def trF (N : ℕ) (η : ℝ) (v : Fin r → ℝ) (i : Fin r) (y : ℤ) (f : Fin r → ℂ) (l : Fin r) : ℂ :=
  ∑ j, (tr N η v i y l j : ℂ) * f j

lemma trF_eq (i : Fin r) (y : ℤ) (f : Fin r → ℂ) (l : Fin r) :
    trF N η v i y f l = r * ∑ ω : Out r N, if ω.1 i = l then (wt η v ω : ℂ) * f (rd i 0 y ω) else 0 := by
  simp only [trF, tr, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (rd i 0 y ω) fun j hj => by simp [hj.symm]]
  by_cases h : ω.1 i = l <;> simp [h]

/-- the comparison kernel -/
noncomputable def kP (N : ℕ) (η : ℝ) (v : Fin r → ℝ) (i m : Fin r) (y z : ℤ) (s t : Fin r) : ℂ :=
  ∑ ω : Out r N, (wt η v ω : ℂ) * (tr N η v i y (ω.1 i) s * tr N η v m z (ω.1 m) t)

lemma form_kP (i m : Fin r) (y z : ℤ) (f ψ : Fin r → ℂ) :
    form (kP N η v i m y z) f ψ =
      ∑ ω : Out r N, wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m)) := by
  simp only [form, kP, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp only [trF, Complex.real_smul]
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

lemma rd_zero_zero (h : Small r N η a v) (i : Fin r) (f : Fin r → ℝ) :
    ∑ ω : Out r N, wt η v ω * f (ω.1 i) = ∑ j, 1 / (r : ℝ) * f j := by
  have := sum_rd (N := N) (x := 0) (y := 0) (by have := h.hr; omega) η h.hv i (by simp) (by simp) f
  simpa using this

lemma rd_zero_zeroC (h : Small r N η a v) (i : Fin r) (f : Fin r → ℂ) :
    ∑ ω : Out r N, wt η v ω • f (ω.1 i) = ∑ j, 1 / (r : ℂ) * f j := by
  apply Complex.ext
  · have := rd_zero_zero h i fun j => (f j).re
    simp only [Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul]
    rw [this]; refine sum_congr rfl fun j _ => ?_
    rw [show 1 / (r : ℂ) = ((1 / r : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  · have := rd_zero_zero h i fun j => (f j).im
    simp only [Complex.im_sum, Complex.real_smul, Complex.im_ofReal_mul]
    rw [this]; refine sum_congr rfl fun j _ => ?_
    rw [show 1 / (r : ℂ) = ((1 / r : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]

/-- the mean of the conditional mean -/
lemma sum_trF (h : Small r N η a v) (i : Fin r) (y : ℤ) (f : Fin r → ℂ) :
    ∑ ω : Out r N, wt η v ω • trF N η v i y f (ω.1 i) = ∑ ω : Out r N, wt η v ω • f (rd i 0 y ω) := by
  rw [rd_zero_zeroC h i (trF N η v i y f)]
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [trF_eq, ← mul_assoc, one_div, inv_mul_cancel₀ hr, one_mul]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp

lemma trF_one (h : Small r N η a v) (i : Fin r) (y : ℤ) (l : Fin r) : trF N η v i y (fun _ => 1) l = 1 := by
  rw [trF_eq]
  have := rd_zero_zeroC h i fun j => if j = l then 1 else 0
  simp only [mul_one]
  simp only [smul_ite, smul_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    Complex.real_smul] at this
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  rw [this]; field_simp

/-- the conditional mean is close to the function -/
lemma trF_sub_le (h : Small r N η a v) (i : Fin r) {y : ℤ} (f : Fin r → ℂ) {B : ℝ} (hB : ∀ j, ‖f j‖ ≤ B) (l : Fin r) :
    ‖trF N η v i y f l - f l‖ ≤ 4 * r * a * η * y.natAbs * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hr1 : 1 ≤ r := by have := h.hr; omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hfac : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  have ha0 := h.a_nonneg
  have e1 : trF N η v i y f l - f l = r * ∑ ω : Out r N, wt η v ω • (if ω.1 i = l then f (rd i 0 y ω) - f l else 0) := by
    have h1 := trF_one h i y l
    have h2 : f l = f l * trF N η v i y (fun _ => 1) l := by rw [h1, mul_one]
    have h3 : ∑ ω : Out r N, wt η v ω • (if ω.1 i = l then f (rd i 0 y ω) - f l else 0) =
        ∑ ω : Out r N, (if ω.1 i = l then (wt η v ω : ℂ) * f (rd i 0 y ω) else 0) -
          f l * ∑ ω : Out r N, (if ω.1 i = l then (wt η v ω : ℂ) * 1 else 0) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hc : ω.1 i = l
      · simp only [hc, ite_true, Complex.real_smul]; ring
      · simp [hc]
    rw [h3]
    conv_lhs => rw [h2]
    rw [trF_eq, trF_eq]; ring
  rw [e1, norm_mul, Complex.norm_natCast, sum_wt, norm_smul, Real.norm_of_nonneg (by positivity)]
  have key : ∀ π : Equiv.Perm (Fin r), ‖(1 - total N η v π) • (if (π, (none : Option (Fin r × Slot N))).1 i = l then
      f (rd i 0 y (π, (none : Option (Fin r × Slot N)))) - f l else 0) + ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) •
        (if (π, some q).1 i = l then f (rd i 0 y (π, some q)) - f l else 0)‖ ≤ y.natAbs * (η * (2 * a) * (2 * B)) := by
    intro π
    have z1 : (1 - total N η v π) • (if (π, (none : Option (Fin r × Slot N))).1 i = l then
      f (rd i 0 y (π, (none : Option (Fin r × Slot N)))) - f l else 0) = 0 := by
      by_cases hc : π i = l <;> simp [hc]
    rw [z1, zero_add]
    set T : Finset (Fin r × Slot N) := {i} ×ˢ univ.filter fun s : Slot N => ¬(Sees 0 s ↔ Sees y s) with hT
    have cT : (T.card : ℝ) ≤ y.natAbs := by
      rw [hT, card_product, card_singleton, one_mul]
      have := card_sees (N := N) 0 y
      simp only [zero_sub, Int.natAbs_neg] at this
      exact_mod_cast this
    rw [← sum_subset (subset_univ T)]
    · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (η * (2 * a) * (2 * B)) fun q _ => ?_).trans ?_)
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h.hη (rate_nonneg hr1 _ _ _ _))]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (rate_le hr1 h.ha _ _ _) h.hη) ?_ (norm_nonneg _)
          (by have := h.hη; positivity)
        split_ifs
        · exact (norm_sub_le _ _).trans (by linarith [hB (rd i 0 y (π, some q)), hB l])
        · rw [norm_zero]; positivity
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right cT (by have := h.hη; positivity)
    · intro q _ hq
      have : ¬(q.1 = i ∧ Sees y q.2) := by
        rintro ⟨h1, h2⟩
        apply hq
        simp only [hT, mem_product, mem_singleton, mem_filter, mem_univ, true_and]
        exact ⟨h1, fun h3 => not_sees_zero _ (h3.2 h2)⟩
      by_cases hc : π i = l
      · simp only [rd_some, this, not_sees_zero, and_false, ite_false, hc, sub_self, ite_self, smul_zero]
      · simp only [hc, ite_false, smul_zero]
  -- only the placements with `π i = l` contribute
  have hcard : ∑ π : Equiv.Perm (Fin r), (if π i = l then (1 : ℝ) else 0) = r.factorial / r := by
    rw [sum_perm_one i fun j => if j = l then (1 : ℝ) else 0]; simp
  have key2 : ∀ π : Equiv.Perm (Fin r), ‖(1 - total N η v π) • (if (π, (none : Option (Fin r × Slot N))).1 i = l then
      f (rd i 0 y (π, (none : Option (Fin r × Slot N)))) - f l else 0) + ∑ q : Fin r × Slot N, (η * rate v π q.1 q.2) •
        (if (π, some q).1 i = l then f (rd i 0 y (π, some q)) - f l else 0)‖ ≤
      (if π i = l then (1 : ℝ) else 0) * (y.natAbs * (η * (2 * a) * (2 * B))) := by
    intro π
    by_cases hc : π i = l
    · have := key π
      simpa only [hc, ite_true, one_mul] using this
    · simp [hc]
  calc (r : ℝ) * ((r.factorial : ℝ)⁻¹ * ‖_‖)
      ≤ r * ((r.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin r), (if π i = l then (1 : ℝ) else 0) *
          (y.natAbs * (η * (2 * a) * (2 * B)))) := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun π _ => key2 π)
    _ = y.natAbs * (η * (2 * a) * (2 * B)) := by rw [← sum_mul, hcard]; field_simp
    _ ≤ 4 * r * a * η * y.natAbs * B := by
        have h3 : 0 ≤ a * η * y.natAbs * B := by have := h.hη; positivity
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        nlinarith

lemma nB_zero_le (h : Small r N η a v) {y : ℤ} (hy : |y| ≤ 2 * N) (ψ : Fin r → ℂ) : nB η v 0 ψ ≤ 2 * nB η v y ψ := by
  refine abs_le_of_sq_le_sq' ?_ (by have := nB_nonneg η v y ψ; positivity) |>.2
  rw [mul_pow, h.nB_sq hy, h.nB_sq (by simp), mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 := h.law_ge hy j
  have h2 := h.κ_le
  have hr := h.r_ge
  have h3 : law η v 0 j ≤ 2 ^ 2 * law η v y j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num))
    simp only [law, Int.cast_zero, mul_zero, zero_mul, sub_zero]
    rw [← mul_div_assoc]
    gcongr; linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖ψ j‖)]

/-- both kernels are close to the one of the letters at time `0` -/
lemma block_pair (h : Small r N η a v) {i m l : Fin r} (him : i ≠ m) (hil : l ≠ i) (hml : m ≠ l) {y z : ℤ} (hy : |y| ≤ N)
    (hz : |z| ≤ N) {H a0 : ℝ} (hH : (y.natAbs + z.natAbs : ℝ) ≤ H) (ha0 : a ≤ a0) :
    Block (push (wt η v) (rd (N := N) i 0 y)) (law η v (z - 0))
      (fun s t => kP N η v i m y z s t - fib (wU η v 0 0) (rd (N := N) i 0 y) (rd m 0 z) s t) 0
      (a * (32 * r * r.factorial * a0 * η * H)) (a * (32 * r * r.factorial * a0 * η * H))
      (32 * r * r.factorial * a0 * η * H) := by
  have hη := h.hη
  have h0 := h.a_nonneg
  have h00 := h0.trans ha0
  have hr := h.r_ge
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hfac : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  have hy2 : |y| ≤ 2 * N := hy.trans (by omega)
  have hz2 : |z| ≤ 2 * N := hz.trans (by omega)
  have eF : ∀ f ψ, form (fun s t => kP N η v i m y z s t - fib (wU η v 0 0) (rd (N := N) i 0 y) (rd m 0 z) s t) f ψ =
      ∑ ω : Out r N, wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m)) -
        ∑ ω : Out r N, wt η v ω • (f (rd i 0 y ω) * ψ (rd m 0 z ω)) := by
    intro f ψ
    have : form (fun s t => kP N η v i m y z s t - fib (wU η v 0 0) (rd (N := N) i 0 y) (rd m 0 z) s t) f ψ =
        form (kP N η v i m y z) f ψ - form (fib (wU η v 0 0) (rd (N := N) i 0 y) (rd m 0 z)) f ψ := by
      simp only [form, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [this, form_kP, form_fib]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    simp [wU]
  have pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ a * (32 * r * r.factorial * a0 * η * H) * x := fun x hx => by positivity
  constructor
  · rw [eF]; simp only [trF_one h]; simp
  · intro ψ _
    rw [eF]
    simp only [trF_one h, one_mul]
    rw [sum_trF h, sub_self, norm_zero]
    exact pos _ (nrm_nonneg _ _)
  · intro f _
    rw [eF]
    simp only [trF_one h, mul_one]
    rw [sum_trF h, sub_self, norm_zero]
    exact pos _ (nrm_nonneg _ _)
  · intro f ψ _ _
    have admO : ∀ (i m : Fin r) (y : ℤ), i ≠ m → l ≠ i → m ≠ l → ∀ f : Fin r → ℂ,
        Adm ∅ m l fun ω : Out r N => f (rd i 0 y ω) := by
      intro i m y h1 h2 h3 f
      have ho : Obs {i} (fun _ => y) ∅ m l := by
        refine ⟨by simp, ?_, by simp [h1.symm], by simp [h2], h3⟩
        intro e he _
        rw [mem_singleton] at he ⊢
        rw [he]; exact add_one_ne (by have := h.hr; omega) i
      have := ho.adm (N := N) (by have := h.hr; omega) fun s => f (s.1 i)
      simpa [see] using this
    rw [eF, nrm_push, show nrm (law η v (z - 0)) ψ = nB η v z ψ by rw [sub_zero]; rfl]
    have eA : nA (N := N) η v (fun ω => f (rd i 0 y ω)) = nB η v y f := by
      rw [nA_rd h (by simp) hy, sub_zero]
    rw [eA]
    set A := nB η v y f with hA
    set B := nB η v z ψ with hB
    have hA0 : 0 ≤ A := nB_nonneg _ _ _ _
    have hB0 : 0 ≤ B := nB_nonneg _ _ _ _
    set K : ℝ := 2 * r.factorial with hK
    have hKK : √K * √K = K := Real.mul_self_sqrt (by positivity)
    -- the joint law against the letters at time zero
    have c1 := change (x := 0) (y := z) (x' := 0) (y' := 0) h (admO i m y him hil hml f) (by simpa using hz2) ψ
      (U := fun _ => 1) zero_le_one (fun _ => by simp)
    have c2 := change (x := 0) (y := y) (x' := 0) (y' := 0) h (admO m i 0 him.symm hml.symm hil.symm ψ)
      (by simpa using hy2) f (U := fun _ => 1) zero_le_one (fun _ => by simp)
    rw [eA] at c1
    have eB : nA (N := N) η v (fun ω => ψ (rd m 0 0 ω)) = nB η v 0 ψ := by
      rw [nA_rd h (by simp) (by simp), sub_zero]
    rw [eB] at c2
    simp only [sub_zero, sub_self, Int.natAbs_zero, Nat.cast_zero, zero_add, one_mul, mul_one, rd_zero, ← hA, ← hB] at c1 c2
    have hB2 := nB_zero_le h hz2 ψ
    -- the conditional means against the letters
    have bA := h.le_nB hy2 f
    have bB := h.le_nB hz2 ψ
    rw [← hK, ← hA] at bA
    rw [← hK, ← hB] at bB
    have t1 := trF_sub_le h i (y := y) f bA
    have t2 := trF_sub_le h m (y := z) ψ bB
    have t3 : ∀ l, ‖trF N η v m z ψ l‖ ≤ 2 * (√K * B) := by
      intro l
      have e : 4 * r * a * η * z.natAbs ≤ 1 := by
        have h1 : (z.natAbs : ℝ) ≤ N := by
          have : (z.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hz
          exact_mod_cast this
        calc 4 * r * a * η * z.natAbs ≤ 4 * r * a * η * N := by gcongr
          _ = 4 * r * η * N * a := by ring
          _ ≤ 1 := by linarith [h.κ_le]
      have h2 : ‖trF N η v m z ψ l‖ ≤ ‖trF N η v m z ψ l - ψ l‖ + ‖ψ l‖ := by
        simpa using norm_add_le (trF N η v m z ψ l - ψ l) (ψ l)
      have h3 := t2 l
      have h4 : 4 * r * a * η * z.natAbs * (√K * B) ≤ 1 * (√K * B) := mul_le_mul_of_nonneg_right e (by positivity)
      linarith [bB l]
    set ey : ℝ := 4 * r * a * η * y.natAbs with hey
    set ez : ℝ := 4 * r * a * η * z.natAbs with hez
    have hey0 : 0 ≤ ey := by positivity
    have hez0 : 0 ≤ ez := by positivity
    have c3 : ‖∑ ω : Out r N, wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m) - f (ω.1 i) * ψ (ω.1 m))‖ ≤
        (2 * ey + ez) * K * (A * B) := by
      refine (norm_sum_le _ _).trans ?_
      have b : ∀ ω : Out r N, ‖wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m) - f (ω.1 i) * ψ (ω.1 m))‖ ≤
          wt η v ω * ((2 * ey + ez) * K * (A * B)) := by
        intro ω
        rw [norm_smul, Real.norm_of_nonneg (h.wt_nonneg ω)]
        refine mul_le_mul_of_nonneg_left ?_ (h.wt_nonneg ω)
        have e : trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m) - f (ω.1 i) * ψ (ω.1 m) =
            (trF N η v i y f (ω.1 i) - f (ω.1 i)) * trF N η v m z ψ (ω.1 m) +
              f (ω.1 i) * (trF N η v m z ψ (ω.1 m) - ψ (ω.1 m)) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have g1 := mul_le_mul (t1 (ω.1 i)) (t3 (ω.1 m)) (norm_nonneg _) (by positivity)
        have g2 := mul_le_mul (bA (ω.1 i)) (t2 (ω.1 m)) (norm_nonneg _) (by positivity)
        refine (add_le_add g1 g2).trans (le_of_eq ?_)
        linear_combination (2 * ey + ez) * (A * B) * hKK
      refine (sum_le_sum fun ω _ => b ω).trans (le_of_eq ?_)
      rw [← sum_mul, sum_wt_one, one_mul]
    -- collect
    have e : ∑ ω : Out r N, wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m)) -
        ∑ ω : Out r N, wt η v ω • (f (rd i 0 y ω) * ψ (rd m 0 z ω)) =
        ∑ ω : Out r N, wt η v ω • (trF N η v i y f (ω.1 i) * trF N η v m z ψ (ω.1 m) - f (ω.1 i) * ψ (ω.1 m)) +
        ∑ ω : Out r N, wt η v ω • (f (rd i 0 y ω) * (ψ (ω.1 m) - ψ (rd m 0 z ω))) +
        ∑ ω : Out r N, wt η v ω • (ψ (ω.1 m) * (f (ω.1 i) - f (rd i 0 y ω))) := by
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [Complex.real_smul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add c3 c1)) c2).trans ?_)
    have q1 : a * η * y.natAbs + a * η * z.natAbs ≤ a0 * η * H := by
      rw [← mul_add]; gcongr
    have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
    have q2 : 8 * r.factorial * a * η * y.natAbs * (nB η v 0 ψ * A) ≤ 16 * r.factorial * (a * η * y.natAbs) * (A * B) := by
      calc _ ≤ 8 * r.factorial * a * η * y.natAbs * (2 * B * A) := by gcongr
        _ = _ := by ring
    have hfy : 0 ≤ r.factorial * (a * η * y.natAbs) * (A * B) := by positivity
    have hfz : 0 ≤ r.factorial * (a * η * z.natAbs) * (A * B) := by positivity
    calc _ ≤ (2 * ey + ez) * K * (A * B) + 8 * r.factorial * a * η * z.natAbs * (A * B) +
          16 * r.factorial * (a * η * y.natAbs) * (A * B) := by gcongr
      _ = (16 * r + 16) * (r.factorial * (a * η * y.natAbs) * (A * B)) +
          (8 * r + 8) * (r.factorial * (a * η * z.natAbs) * (A * B)) := by rw [hey, hez, hK]; ring
      _ ≤ 32 * r * (r.factorial * (a * η * y.natAbs) * (A * B)) + 32 * r * (r.factorial * (a * η * z.natAbs) * (A * B)) := by
          gcongr <;> linarith
      _ = 32 * r * r.factorial * (a * η * y.natAbs + a * η * z.natAbs) * (A * B) := by ring
      _ ≤ 32 * r * r.factorial * (a0 * η * H) * (A * B) := by gcongr
      _ = _ := by ring

end one

section word
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η a0 S : ℝ} {a : ι → ℝ} {v : ι → Fin r → ℝ}

/-- conditional mean, given the word of row `i` at time `0`, of a function of the word read at `(0, y)` -/
noncomputable def trW (N : ℕ) (η : ℝ) (v : ι → Fin r → ℝ) (i : Fin r) (y : ℤ) (α : (ι → Fin r) → ℝ) (x : ι → Fin r) : ℝ :=
  ∑ w : ι → Fin r, (∏ p, tr N η (v p) i y (x p) (w p)) * α w

/-- **Comparison (B)** -/
theorem pairCompare (h : ∀ p, Small r N η (a p) (v p)) (ha : ∀ p, a p ≤ a0) (ha8 : a0 ≤ 1 / 8) (hS : ∑ p, a p ^ 2 ≤ S)
    {i m : Fin r} (him : i ≠ m) (hr : 3 ≤ r) {y z : ℤ} (hy : |y| ≤ N) (hz : |z| ≤ N) {H : ℝ}
    (hH : (y.natAbs + z.natAbs : ℝ) ≤ H) (hH1 : 0 < a0 * η * H) (hH2 : 32 * r * r.factorial * a0 * η * H < 1 / 16)
    (α β : (ι → Fin r) → ℝ) :
    |EW N η v (fun ω => trW N η v i y α (fun p => (ω p).1 i) * trW N η v m z β (fun p => (ω p).1 m)) -
        EW N η v (fun ω => α (fun p => rd i 0 y (ω p)) * β (fun p => rd m 0 z (ω p)))| ≤
      2 * r * cmpC r S * (a0 * η * H) * (√(EW N η v fun ω => α (fun p => rd i 0 y (ω p)) ^ 2) *
          √(EW N η v fun ω => β (fun p => rd m 0 z (ω p)) ^ 2)) := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, m} : Finset (Fin r)) := by
    by_contra hc; push Not at hc
    have := card_le_card (fun x _ => hc x : (univ : Finset (Fin r)) ⊆ {i, m})
    rw [card_univ, Fintype.card_fin] at this
    have := (this.trans card_le_two); omega
  simp only [mem_insert, mem_singleton, not_or] at hl
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hr0 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hz2 : |z| ≤ 2 * N := hz.trans (by omega)
  have adm : ∀ f : Fin r → ℂ, Adm ∅ m l fun ω : Out r N => f (rd i 0 y ω) := by
    intro f
    have ho : Obs {i} (fun _ => y) ∅ m l := by
      refine ⟨by simp, ?_, by simp [him.symm], by simp [hl.1], fun e => hl.2 e.symm⟩
      intro e he _
      rw [mem_singleton] at he ⊢
      rw [he]; exact add_one_ne (by omega) i
    have := ho.adm (N := N) (by omega) fun s => f (s.1 i)
    simpa [see] using this
  have hν : ∀ p : ι, law η (v p) (z - 0) = push (wt η (v p)) (rd (N := N) m 0 z) := fun p => (push_rd (h p) (by simp) hz).symm
  have key := perturb (μ := fun p => push (wt η (v p)) (rd (N := N) i 0 y)) (ν := fun p => law η (v p) (z - 0))
    (fun p => push_nonneg (h p).wt_nonneg _)
    (fun p => by have := sum_push (wt η (v p)) (rd (N := N) i 0 y) fun _ => 1; simpa [sum_wt_one] using this)
    (fun p => (h p).law_pos (by simpa using hz2)) (fun p => (h p).law_sum _)
    (K := fun p => fib (wU η (v p) 0 0) (rd (N := N) i 0 y) (rd m 0 z))
    (D := fun p s t => kP N η (v p) i m y z s t - fib (wU η (v p) 0 0) (rd (N := N) i 0 y) (rd m 0 z) s t)
    (ε := a) (ρ := 7 / 8) (h := 32 * r * r.factorial * a0 * η * H) (S := S) (fun p => (h p).a_nonneg) (by norm_num)
    (by norm_num) (by have : 0 < 32 * r * r.factorial * (a0 * η * H) := by positivity
                      linarith)
    (by linarith) hS
    (fun p => block_K (h p) ((ha p).trans ha8) adm (by simp) hz (fun ω => by simpa using (h p).a_nonneg) (by simp) (by simp))
    (fun p => block_pair (h p) him hl.1 (fun e => hl.2 e.symm) hy hz hH (ha p))
    (fun x => (α x : ℂ)) (fun x => (β x : ℂ))
  simp only [add_sub_cancel, fib_prod] at key
  rw [form_fib] at key
  simp only [hν] at key
  rw [nrm_word (rd i 0 y) α, nrm_word (rd m 0 z) β] at key
  have e2 : form (fun (x : ι → Fin r) (y1 : ι → Fin r) => ∏ p, kP N η (v p) i m y z (x p) (y1 p)) (fun x => (α x : ℂ))
      (fun x => (β x : ℂ)) =
      ((EW N η v (fun ω => trW N η v i y α (fun p => (ω p).1 i) * trW N η v m z β (fun p => (ω p).1 m)) : ℝ) : ℂ) := by
    simp only [form, kP]
    have : ∀ x y1 : ι → Fin r, ∏ p, ∑ ω : Out r N, (wt η (v p) ω : ℂ) * (tr N η (v p) i y (ω.1 i) (x p) *
        tr N η (v p) m z (ω.1 m) (y1 p)) = ∑ ω : ι → Out r N, ∏ p, ((wt η (v p) (ω p) : ℂ) *
          (tr N η (v p) i y ((ω p).1 i) (x p) * tr N η (v p) m z ((ω p).1 m) (y1 p))) := fun x y1 => by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    simp only [this, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    simp only [imean, trW, Complex.ofReal_sum]
    refine sum_congr rfl fun ω _ => ?_
    push_cast
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [prod_mul_distrib]; ring
  rw [e2] at key
  have e3 : ∑ ω : ι → Out r N, (∏ p, wU η (v p) 0 0 (ω p)) * ((α fun p => rd i 0 y (ω p) : ℂ) * (β fun p => rd m 0 z (ω p) : ℂ)) =
      ((EW N η v (fun ω => α (fun p => rd i 0 y (ω p)) * β (fun p => rd m 0 z (ω p))) : ℝ) : ℂ) := by
    simp only [imean, wU, zero_mul, add_zero, mul_one]; push_cast; rfl
  rw [e3, ← Complex.ofReal_sub, Complex.norm_real] at key
  refine le_trans key (le_of_eq ?_)
  rw [cmpC, show 8 * S / (1 - 7 / 8) = 64 * S by ring]; ring

/-- `trW` is the conditional mean -/
lemma trW_spec (h : ∀ p, Small r N η (a p) (v p)) (i : Fin r) (y : ℤ) (l α : (ι → Fin r) → ℝ) :
    EW N η v (fun ω => l (fun p => (ω p).1 i) * trW N η v i y α (fun p => (ω p).1 i)) =
      EW N η v (fun ω => l (fun p => (ω p).1 i) * α (fun p => rd i 0 y (ω p))) := by
  -- both sides are sums over the pair of words
  have h1 : ∀ g : (ι → Fin r) → ℝ, EW N η v (fun ω => g (fun p => (ω p).1 i)) = ∑ x, (∏ _p : ι, 1 / (r : ℝ)) * g x := by
    intro g
    have e := sum_push (fun ω : ι → Out r N => ∏ p, wt η (v p) (ω p)) (fun ω p => (ω p).1 i) g
    simp only [imean]
    rw [← e]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [← push_prod (fun p => wt η (v p)) (fun ω : Out r N => ω.1 i) x]
    refine prod_congr rfl fun p _ => ?_
    have := rd_zero_zero (h p) i fun j => if j = x p then 1 else 0
    simpa [push] using this
  have h2 := sum_push (fun ω : ι → Out r N => ∏ p, wt η (v p) (ω p)) (fun ω p => ((ω p).1 i, rd i 0 y (ω p)))
    fun u : ι → Fin r × Fin r => l (fun p => (u p).1) * α fun p => (u p).2
  rw [h1 fun x => l x * trW N η v i y α x]
  simp only [imean]
  rw [← h2, ← (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin r) (fun _ => Fin r)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [trW, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← push_prod (fun p => wt η (v p)) (fun ω : Out r N => (ω.1 i, rd i 0 y ω))]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have e : ∀ p, push (wt η (v p)) (fun ω : Out r N => (ω.1 i, rd i 0 y ω))
      ((Equiv.arrowProdEquivProdArrow ι (fun _ => Fin r) (fun _ => Fin r)).symm (x, w) p) =
      1 / r * tr N η (v p) i y (x p) (w p) := by
    intro p
    simp only [push, tr, ← mul_assoc, one_div, inv_mul_cancel₀ hr, one_mul]
    refine sum_congr rfl fun ω _ => ?_
    simp [Equiv.arrowProdEquivProdArrow]
  simp only [e, prod_mul_distrib]
  simp [Equiv.arrowProdEquivProdArrow]; ring

end word

end Packets
