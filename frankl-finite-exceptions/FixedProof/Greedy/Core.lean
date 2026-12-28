module

public import FixedProof.Greedy.Twist
public import FixedProof.Last.Mean

@[expose] public section

/-! Lemma 31 for abstract designations: `Σ_i E T_i ≤ C S² / M`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Greedy
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}

/-! ## Sums over the clip -/

theorem sum_step (φ : ℤ → ℝ) (a : ℤ) (k : ℕ) : ∑ j ∈ Ioc a (a + k), (φ j - φ (j - 1)) = φ (a + k) - φ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : Ioc a (a + (k + 1 : ℕ)) = insert (a + (k + 1 : ℕ)) (Ioc a (a + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp), ih, show a + ((k + 1 : ℕ) : ℤ) - 1 = a + k by push_cast; ring]; ring

theorem sum_upto (φ : ℤ → ℝ) {A A' J : ℤ} (h1 : A ≤ J) (h2 : J ≤ A') :
    ∑ j ∈ Ioc A A', (if j ≤ J then (1 : ℝ) else 0) * (φ j - φ (j - 1)) = φ J - φ A := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
  have e : J = A + k := by omega
  subst e
  rw [← sum_step φ A k]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1; ext x; simp only [mem_filter, mem_Ioc]; omega

/-- a value at a random place -/
theorem telescope (φ : ℤ → ℝ) {A A' J : ℤ} (h1 : A ≤ J) (h2 : J ≤ A') (h3 : A ≤ 0) (h4 : 0 ≤ A') :
    φ J - φ 0 = ∑ j ∈ Ioc A A', ((if j ≤ J then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (φ j - φ (j - 1)) := by
  simp only [sub_mul (if _ ≤ J then (1 : ℝ) else 0), sum_sub_distrib]
  rw [sum_upto φ h1 h2, sum_upto φ h3 h4]; ring

/-- the square root of a tail -/
theorem sqrt_tail {S Q x : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (q : ℕ) (h1 : x ≤ 1) (h2 : ((q : ℝ) + 1) ^ 4 * x ≤ Q * S ^ 4) :
    √x ≤ 4 * (1 + √Q) * S ^ 2 * (1 / (S + q) ^ 2) := by
  have q0 : (0 : ℝ) ≤ q := by positivity
  have s0 : 0 < S := by linarith
  have hQ' := Real.sqrt_nonneg Q
  rw [mul_one_div]
  by_cases h : (q : ℝ) + 1 ≤ S
  · refine (Real.sqrt_le_one.mpr h1).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hQ' (sq_nonneg S), mul_nonneg q0 s0.le]
  · push Not at h
    have h3 : √x ≤ √Q * S ^ 2 / (q + 1) ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, mul_pow, Real.sq_sqrt hQ, le_div_iff₀ (by positivity)]
      nlinarith
    refine h3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (S + q) ^ 2 ≤ 4 * ((q : ℝ) + 1) ^ 2 := by nlinarith
    calc √Q * S ^ 2 * (S + q) ^ 2 ≤ √Q * S ^ 2 * (4 * ((q : ℝ) + 1) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg S) (sq_nonneg ((q : ℝ) + 1))]

theorem sum_sqrt_tail {S Q : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (N : ℕ) (x : ℕ → ℝ) (h1 : ∀ q < N, x q ≤ 1)
    (h2 : ∀ q < N, ((q : ℝ) + 1) ^ 4 * x q ≤ Q * S ^ 4) : ∑ q ∈ range N, √(x q) ≤ 8 * (1 + √Q) * S := by
  calc _ ≤ ∑ q ∈ range N, 4 * (1 + √Q) * S ^ 2 * (1 / (S + q) ^ 2) :=
        sum_le_sum fun q hq => sqrt_tail hS hQ q (h1 q (mem_range.mp hq)) (h2 q (mem_range.mp hq))
    _ = 4 * (1 + √Q) * S ^ 2 * ∑ q ∈ range N, 1 / (S + q) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ 4 * (1 + √Q) * S ^ 2 * (2 / S) := by gcongr; exact sum_inv_sq hS N
    _ = _ := by field_simp; ring

/-! ## The setting -/

/-- a weighted law of designations `δ`, acceptance for each of them, and the assumptions of Lemma 31 -/
structure Law {Δ : Type*} [Fintype Δ] (M M' r K B L : ℕ) (e : ℕ → ℕ) (ω : Δ → ℝ) (G : Δ → Acc M M') (S Q : ℝ) : Prop where
  size : Sizes M M' r K B L e
  nonneg : ∀ δ, 0 ≤ ω δ
  mass : ∑ δ, ω δ ≤ 1
  rules : ∀ δ, Rules B L (G δ)
  /-- no division of all free labels with offsets of sum one -/
  none : ∀ δ, ω δ ≠ 0 → ¬ Feas K e (G δ) r 1 univ univ
  hS : 1 ≤ S
  hQ : 0 ≤ Q
  /-- fourth moments of the cutoffs of the rows -/
  mom : ∀ i < r, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ) ^ 4) ≤ Q * S ^ 4

variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {G : Δ → Acc M M'} {S Q : ℝ}

namespace Law
variable (w : Law M M' r K B L e ω G S Q)
include w

theorem Ew_one : Ew M M' ω (fun _ _ _ => 1) ≤ 1 := by
  unfold Ew; simp only [avg_const, mul_one]; exact w.mass

/-- the law of a cutoff does not depend on the start -/
theorem move {i : ℕ} (hi : i < r) {p p' : ℤ} (hr : Room M M' K B L e i p p') (f : ℤ → ℝ) :
    Ew M M' ω (fun δ π π' => f (Tc K B L e (tw (G δ) π π') i p p')) = Ew M M' ω fun δ π π' => f (Tc K B L e (tw (G δ) π π') i 0 0) := by
  have a4 := w.size.LB; have := w.size.hL; have := w.size.Le hi
  obtain ⟨g, g', h⟩ := Tc_move (M := M) (M' := M') hr (by omega) (by omega)
  rw [Ew_congr fun δ π π' => by rw [h]]
  exact Ew_move (Φ := fun δ π π' => f (Tc K B L e (tw (G δ) π π') i 0 0)) g g'

/-- a tail event that is covered by large cutoffs of single rows -/
theorem tail (q : ℕ) (X : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) (hX : ∀ δ π π', X δ π π' ≤ 1) {c : ℝ} (_ : 0 ≤ c)
    (T : ℕ → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ)
    (hT : ∀ i < r, Ew M M' ω (fun δ π π' => (T i δ π π' : ℝ) ^ 4) ≤ Q * S ^ 4)
    (h : ∀ δ, ω δ ≠ 0 → ∀ π π', 0 < X δ π π' → ∃ i < r, (q : ℝ) + 1 ≤ c * |(T i δ π π' : ℝ)|) :
    Ew M M' ω X ≤ 1 ∧ ((q : ℝ) + 1) ^ 4 * Ew M M' ω X ≤ r * c ^ 4 * Q * S ^ 4 := by
  refine ⟨(Ew_mono w.nonneg fun δ _ π π' => hX δ π π').trans w.Ew_one, ?_⟩
  rw [← Ew_mul]
  calc _ ≤ Ew M M' ω fun δ π π' => ∑ i ∈ range r, c ^ 4 * (T i δ π π' : ℝ) ^ 4 := by
        refine Ew_mono w.nonneg fun δ hδ π π' => ?_
        have hn : ∀ i ∈ range r, 0 ≤ c ^ 4 * (T i δ π π' : ℝ) ^ 4 := fun i _ => by positivity
        by_cases h0 : 0 < X δ π π'
        · obtain ⟨i, hi, h1⟩ := h δ hδ π π' h0
          calc ((q : ℝ) + 1) ^ 4 * X δ π π' ≤ ((q : ℝ) + 1) ^ 4 * 1 := by gcongr; exact hX δ π π'
            _ ≤ (c * |(T i δ π π' : ℝ)|) ^ 4 := by rw [mul_one]; gcongr
            _ = c ^ 4 * (T i δ π π' : ℝ) ^ 4 := by rw [mul_pow, Even.pow_abs (by decide)]
            _ ≤ _ := single_le_sum hn (mem_range.mpr hi)
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h0)).trans (sum_nonneg hn)
    _ = ∑ i ∈ range r, c ^ 4 * Ew M M' ω fun δ π π' => (T i δ π π' : ℝ) ^ 4 := by
        rw [Ew_sum]; exact sum_congr rfl fun i _ => Ew_mul _
    _ ≤ ∑ i ∈ range r, c ^ 4 * (Q * S ^ 4) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hT i (mem_range.mp hi)) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

omit w in
theorem sum_clip {A A' : ℕ} (β : ℤ → ℝ) {R : ℝ} (h1 : ∑ q ∈ range A, β (-(q : ℤ)) ≤ R) (h2 : ∑ q ∈ range A', β ((q + 1 : ℕ) : ℤ) ≤ R) :
    ∑ j ∈ Ioc (-(A : ℤ)) A', β j ≤ 2 * R := by rw [sum_Ioc_int]; linarith

/-- the constant of the tails -/
noncomputable def W (r : ℕ) (Q S : ℝ) : ℝ := 8 * (1 + √(r * (r : ℝ) ^ 4 * Q)) * S

omit w in
/-- squares of differences of indicators -/
theorem ind_sq (p q : Prop) [Decidable p] [Decidable q] :
    (((if p then (1 : ℝ) else 0) - if q then 1 else 0) ^ 2 ≤ 1) ∧ (0 < ((if p then (1 : ℝ) else 0) - if q then 1 else 0) ^ 2 → ¬(p ↔ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- tails of `J a` -/
theorem sum_J {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ r) :
    ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), √(Ew M M' ω fun δ π π' =>
      ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) ^ 2) ≤ 2 * W r Q S := by
  have hr := w.size.hr
  have hQ' : 0 ≤ r * (r : ℝ) ^ 4 * Q := by have := w.hQ; positivity
  have hLB := w.size.LB; have hBK := w.size.BK
  refine sum_clip _ (sum_sqrt_tail w.hS hQ' _ (fun q => Ew M M' ω fun δ π π' =>
      ((if -(q : ℤ) ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if -(q : ℤ) ≤ 0 then 1 else 0) ^ 2) ?_ ?_)
    (sum_sqrt_tail w.hS hQ' _ (fun q => Ew M M' ω fun δ π π' =>
      ((if ((q + 1 : ℕ) : ℤ) ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if ((q + 1 : ℕ) : ℤ) ≤ 0 then 1 else 0) ^ 2) ?_ ?_)
  all_goals intro q hq
  -- the lower tail
  · exact (Ew_mono w.nonneg fun δ _ π π' => (ind_sq _ _).1).trans w.Ew_one
  · have c1 : a * (q / a) ≤ q := Nat.mul_div_le q a
    have cB : q / a ≤ B := by
      by_contra h'; push Not at h'
      have : a * B ≤ a * (q / a) := Nat.mul_le_mul_left _ h'.le
      omega
    refine (w.tail q _ (fun δ π π' => (ind_sq _ _).1) (c := r) (by positivity) (fun i δ π π' => if i < a then
      Tc K B L e (tw (G δ) π π') i (i * K + (0 - i * (q / a : ℕ))) (E e i - (0 - i * (q / a : ℕ))) else 0) (fun i hi => ?_) ?_).2
    · by_cases hia : i < a
      · simp only [hia, ite_true]
        have b1 : (i : ℤ) * (q / a : ℕ) ≤ r * B := by gcongr
        have b2 : (0 : ℤ) ≤ i * (q / a : ℕ) := by positivity
        have b3 : (0 : ℤ) ≤ r * B := by positivity
        rw [w.move hi (w.size.room (by omega) (by omega) (by omega) (by rintro rfl; simp)) fun t => (t : ℝ) ^ 4]
        exact w.mom i hi
      · simp only [hia, ite_false]
        have := w.hQ
        have e0 : Ew M M' ω (fun _ _ _ => ((0 : ℤ) : ℝ) ^ 4) = 0 := by unfold Ew; simp
        rw [e0]; positivity
    · intro δ hδ π π' h
      have h3 := (ind_sq _ _).2 h
      obtain ⟨i, hi, h4⟩ := J_low w.size ((w.rules δ).tw π π') h1 h2 (mem_range.mpr hq |> mem_range.mp) (by omega)
      refine ⟨i, by omega, ?_⟩
      simp only [hi, ite_true]
      exact_mod_cast h4
  -- the upper tail
  · exact (Ew_mono w.nonneg fun δ _ π π' => (ind_sq _ _).1).trans w.Ew_one
  · have c1 : (r - a) * (q / (r - a)) ≤ q := Nat.mul_div_le q _
    have hqB : (q : ℤ) + 1 ≤ B := by
      have := w.size.mulL (a := a) (by omega)
      have : ((q + 1 : ℕ) : ℤ) ≤ (a * L : ℕ) := by exact_mod_cast hq
      push_cast at this; omega
    have cB : q / (r - a) ≤ q := Nat.div_le_self _ _
    refine (w.tail q _ (fun δ π π' => (ind_sq _ _).1) (c := r) (by positivity) (fun i δ π π' => if a ≤ i ∧ i + 1 < r then
      Tc K B L e (tw (G δ) π π') i (i * K + (q + 1 - (i - a : ℕ) * (q / (r - a) : ℕ))) (E e i - (q + 1 - (i - a : ℕ) * (q / (r - a) : ℕ)))
      else if i + 1 = r then Tc K B L e (tw (G δ) (π * Fin.revPerm) (π' * Fin.revPerm)) (r - 1) 0 0 else 0) (fun i hi => ?_) ?_).2
    · by_cases hia : a ≤ i ∧ i + 1 < r
      · simp only [hia, and_self, ite_true]
        have b1 : ((i - a : ℕ) : ℤ) * (q / (r - a) : ℕ) ≤ r * B := by gcongr <;> omega
        have b2 : (0 : ℤ) ≤ (i - a : ℕ) * (q / (r - a) : ℕ) := by positivity
        have b3 : (B : ℤ) ≤ r * B := by
          have : (1 : ℤ) * B ≤ r * B := by gcongr; exact_mod_cast (by omega : 1 ≤ r)
          linarith
        rw [w.move hi (w.size.room (by omega) (by omega) (by omega) (by omega)) fun t => (t : ℝ) ^ 4]
        exact w.mom i hi
      · simp only [hia, ite_false]
        by_cases hir : i + 1 = r
        · simp only [hir, ite_true]
          rw [Ew_move (Φ := fun δ π π' => ((Tc K B L e (tw (G δ) π π') (r - 1) 0 0 : ℤ) : ℝ) ^ 4) Fin.revPerm Fin.revPerm]
          exact w.mom _ (by omega)
        · simp only [hir, ite_false]
          have := w.hQ
          have e0 : Ew M M' ω (fun _ _ _ => ((0 : ℤ) : ℝ) ^ 4) = 0 := by unfold Ew; simp
          rw [e0]; positivity
    · intro δ hδ π π' h
      have h3 := (ind_sq _ _).2 h
      have g := (w.rules δ).tw π π'
      have hno : ¬ Feas K e (tw (G δ) π π') r 1 univ univ := by
        rw [Feas_tw, smul_finset_univ, smul_finset_univ]; exact w.none δ hδ
      rcases J_high w.size g hno (lastCut w.size (w.rules δ) π π') h1 h2 (q := q) (by push_cast at h3; omega) with ⟨i, h4, h5, h6⟩ | h6
      · refine ⟨i, by omega, ?_⟩
        simp only [h4, h5, and_self, ite_true]
        exact_mod_cast h6
      · refine ⟨r - 1, by omega, ?_⟩
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact_mod_cast h6

/-- tails of the cutoff of a row -/
theorem sum_T {i : ℕ} (hi : i < r) {p p' : ℤ} (hr : Room M M' K B L e i p p') :
    ∑ l ∈ Ioc (-(B : ℤ)) L, √(Ew M M' ω fun δ π π' =>
      ((if l ≤ Tc K B L e (tw (G δ) π π') i p p' then (1 : ℝ) else 0) - if l ≤ 0 then 1 else 0) ^ 2) ≤ 2 * W r Q S := by
  have hr3 := w.size.hr
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hQ' : 0 ≤ r * (r : ℝ) ^ 4 * Q := by have := w.hQ; positivity
  have hm : ∀ i' < r, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i p p' : ℝ) ^ 4) ≤ Q * S ^ 4 := fun _ _ => by
    rw [w.move hi hr fun t => (t : ℝ) ^ 4]; exact w.mom i hi
  have key : ∀ (l : ℤ) (q : ℕ), (l = -(q : ℤ) ∨ l = (q + 1 : ℕ)) → ((q : ℝ) + 1) ^ 4 * Ew M M' ω (fun δ π π' =>
      ((if l ≤ Tc K B L e (tw (G δ) π π') i p p' then (1 : ℝ) else 0) - if l ≤ 0 then 1 else 0) ^ 2) ≤ r * (r : ℝ) ^ 4 * Q * S ^ 4 := fun l q hl => by
    refine (w.tail q _ (fun δ π π' => (ind_sq _ _).1) (c := r) (by positivity) (fun _ δ π π' => Tc K B L e (tw (G δ) π π') i p p') hm ?_).2
    intro δ _ π π' h
    have h3 := (ind_sq _ _).2 h
    refine ⟨i, hi, ?_⟩
    have h4 : (q : ℤ) + 1 ≤ |Tc K B L e (tw (G δ) π π') i p p'| := by rw [le_abs]; push_cast at hl; omega
    have h5 : (q : ℝ) + 1 ≤ |(Tc K B L e (tw (G δ) π π') i p p' : ℝ)| := by exact_mod_cast h4
    nlinarith [abs_nonneg (Tc K B L e (tw (G δ) π π') i p p' : ℝ)]
  refine sum_clip _ (sum_sqrt_tail w.hS hQ' _ (fun q => Ew M M' ω fun δ π π' =>
      ((if -(q : ℤ) ≤ Tc K B L e (tw (G δ) π π') i p p' then (1 : ℝ) else 0) - if -(q : ℤ) ≤ 0 then 1 else 0) ^ 2) ?_ ?_)
    (sum_sqrt_tail w.hS hQ' _ (fun q => Ew M M' ω fun δ π π' =>
      ((if ((q + 1 : ℕ) : ℤ) ≤ Tc K B L e (tw (G δ) π π') i p p' then (1 : ℝ) else 0) - if ((q + 1 : ℕ) : ℤ) ≤ 0 then 1 else 0) ^ 2) ?_ ?_)
  all_goals intro q _
  · exact (Ew_mono w.nonneg fun δ _ π π' => (ind_sq _ _).1).trans w.Ew_one
  · exact key _ q (.inl rfl)
  · exact (Ew_mono w.nonneg fun δ _ π π' => (ind_sq _ _).1).trans w.Ew_one
  · exact key _ q (.inr rfl)

end Law
end Last.Greedy
