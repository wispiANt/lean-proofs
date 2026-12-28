module

public import FixedProof.Corner.MainNice

@[expose] public section

/-! Lemma 6: transversals with a witness far from `w`, rows with a late own witness, rows with many labels. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ : ℝ} {P : Dat r}

/-- all rows in `Cn n d`, witness `v` for all members -/
def WQ (P : Dat r) (v : ℕ) (Q : Finset (Fin r → Finset ℕ)) : Prop :=
  (∀ A ∈ Q, ∀ i, A i ∈ Cn P.n P.d) ∧ ∀ A ∈ Q, ∑ i, sz v (A i) + P.t ≤ v

theorem WQ.room (N : Nice δ P) {v : ℕ} (hv : v ≤ P.n) {Q : Finset (Fin r → Finset ℕ)} (h : WQ P v Q) (hQ : Q.Nonempty) :
    (P.n : ℝ) + 1 ≤ 4 / P.h * (P.n - v + 1) := by
  obtain ⟨A, hA⟩ := hQ
  have h1 : ∀ i, P.d ≤ sz v (A i) + (P.n - v) := fun i => by
    have := sz_le_add hv (A i); rwa [sz_top (h.1 A hA i)] at this
  have h2 : r * P.d ≤ ∑ i, sz v (A i) + r * (P.n - v) := by
    calc r * P.d = ∑ _i : Fin r, P.d := by simp
      _ ≤ ∑ i, (sz v (A i) + (P.n - v)) := sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_add_distrib]; simp
  have h3 := h.2 A hA
  have h4 : r * P.d + P.t ≤ v + r * (P.n - v) := by omega
  have h5 : (r:ℝ) * P.d + P.t ≤ v + r * (P.n - v) := by
    have : ((r * P.d + P.t : ℕ):ℝ) ≤ ((v + r * (P.n - v) : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast [Nat.cast_sub hv] at this; exact this
  have hh := N.h0
  have e := P.h_eq
  have hr := P.r3'
  have ht := P.t0
  have hvn : (v:ℝ) ≤ P.n := by exact_mod_cast hv
  have hu := P.u0
  have n0 := P.n0
  have h6 : P.h * P.n / 2 ≤ P.n - v := by
    have h7 : r * (P.h * P.n / 2) ≤ r * (P.n - v) := by linarith
    exact le_of_mul_le_mul_left h7 P.r0
  have h1 : P.h ≤ 1 := by linarith [N.hle, N.d1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  linarith

/-- uniform bound of the row moments: the constant of `row_bound` -/
def RB (C : ℝ) (P : Dat r) : Prop := ∀ v j : ℕ, v ≤ j → j ≤ P.n → ∀ l m : ℝ, |l| ≤ 1 → |m| ≤ 1 → ∀ q : ℝ, (P.n:ℝ) + 1 ≤ q * (P.n - j + 1) →
    rowE P.n P.d P.a P.b v (fun A => Real.exp (l * sz v A + m * ((sz j A : ℝ) - sz v A))) ≤
      C * √q * Real.exp (v * (P.a * l + l ^ 2) + (j - v) * (P.b * m + m ^ 2))

theorem sqrt_le_self' {q : ℝ} (h : 1 ≤ q) : √q ≤ q := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- a witness far from `w` -/
theorem tail_far (N : Nice δ P) {C : ℝ} (hC : 1 ≤ C) (hR : RB C P) {v : ℕ} (hv : v ≤ P.n) {Q : Finset (Fin r → Finset ℕ)} (hQ : WQ P v Q) :
    (Q.card : ℝ) ≤ P.un ^ r * ((4 * C / P.h) ^ r * Real.exp (-(P.h ^ 2 * (v - P.w) ^ 2 / (4 * max (v:ℝ) P.w)))) := by
  obtain ⟨c, T⟩ := P.toPar
  have hh := N.h0
  have hC0 : 0 < C := by linarith
  have hu := P.un_pos
  by_cases hQe : Q = ∅
  · rw [hQe, card_empty]; push_cast; positivity
  have hroom := hQ.room N hv (nonempty_iff_ne_empty.mpr hQe)
  have w0 := N.w0
  have hr0 := P.r0
  obtain ⟨M, hM⟩ : ∃ M, M = max (v:ℝ) P.w := ⟨_, rfl⟩
  have M1 : (v:ℝ) ≤ M := hM ▸ le_max_left _ _
  have M2 : P.w ≤ M := hM ▸ le_max_right _ _
  have M0 : 0 < M := by linarith
  have v0 : (0:ℝ) ≤ v := by positivity
  have hle : P.h ≤ 1 / 100 := N.hle.trans N.d1
  obtain ⟨g, hg⟩ : ∃ g, g = |(v:ℝ) - P.w| := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ abs_nonneg _
  have g1 : g ≤ M := by rw [hg, abs_le]; constructor <;> linarith
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * ((v:ℝ) - P.w) = -g := by
    rcases le_total 0 ((v:ℝ) - P.w) with h | h
    · exact ⟨-1, by simp, by rw [hg, abs_of_nonneg h]; ring⟩
    · exact ⟨1, by simp, by rw [hg, abs_of_nonpos h]; ring⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = P.h * g / (4 * M) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have μM : 4 * M * μ = P.h * g := by rw [hμ]; field_simp
  have μh : μ ≤ P.h := by
    rw [hμ, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left g1 hh.le
    have : 0 < P.h * M := by positivity
    linarith
  have hl : |-(σ * μ)| ≤ 1 := by rw [abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg μ0]; linarith
  have hLμ : 0 ≤ σ * μ + Real.log P.ρ * r := by
    have h1 := (abs_le.mp hσ.le).1
    have h2 : Real.log P.ρ * r = P.L := by unfold Dat.L; ring
    have h3 := mul_le_mul_of_nonneg_right h1 μ0
    rw [h2]; linarith [N.L_ge]
  have hx := T.count_rows hv Q hQ.1 (Real.exp_pos (σ * μ * (v - P.t))).le
    (fun _ A => Real.exp (-(σ * μ) * sz v A + 0 * ((sz v A : ℝ) - sz v A))) (fun _ _ => (Real.exp_pos _).le)
    (fun A hA => by
      rw [← Real.exp_sum, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [zero_mul, add_zero]
      rw [← mul_sum]
      have h1 : (∑ i, (sz v (A i) : ℝ)) + P.t ≤ v := by exact_mod_cast hQ.2 A hA
      have := mul_nonneg hLμ (by linarith : 0 ≤ (v:ℝ) - P.t - ∑ i, (sz v (A i) : ℝ))
      linarith)
  refine hx.trans ?_
  have h1 := hR v v le_rfl hv (-(σ * μ)) 0 hl (by simp) (4 / P.h) hroom
  have hq : C * √(4 / P.h) ≤ 4 * C / P.h := by
    have h2 := sqrt_le_self' (show 1 ≤ 4 / P.h by rw [le_div_iff₀ hh]; linarith)
    have := mul_le_mul_of_nonneg_left h2 hC0.le
    have e : 4 * C / P.h = C * (4 / P.h) := by ring
    rw [e]; exact this
  rw [prod_const, card_univ, Fintype.card_fin, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.le _)
  have nn := T.rowE_nonneg v (f := fun A => Real.exp (-(σ * μ) * sz v A + 0 * ((sz v A : ℝ) - sz v A)))
    fun _ => (Real.exp_pos _).le
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)
  calc _ ≤ Real.exp (σ * μ * (v - P.t)) * (4 * C / P.h * Real.exp (v * (P.a * -(σ * μ) + (-(σ * μ)) ^ 2) +
          (v - v) * (P.b * 0 + 0 ^ 2))) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn h2 r) (Real.exp_pos _).le
    _ = (4 * C / P.h) ^ r * Real.exp (μ * (1 - r * P.a) * (σ * (v - P.w)) + r * v * μ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      have : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      have h5 := P.wt
      linear_combination (r * v * μ ^ 2) * this + (σ * μ) * h5
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [hσg, ← hM]
      have e1 : P.h ^ 2 * (v - P.w) ^ 2 / (4 * M) = 4 * M * μ ^ 2 := by
        have : (v - P.w) ^ 2 = g ^ 2 := by rw [hg, sq_abs]
        rw [this, hμ]; field_simp
      rw [e1]
      have e2 : 0.99 * (r * P.h) ≤ 1 - r * P.a := by
        have h3 := mul_le_mul_of_nonneg_left N.a1 hr0.le
        have e : r * (1 / r - P.a) = 1 - r * P.a := by field_simp
        rw [e] at h3
        have := mul_le_mul_of_nonneg_right N.d1 (mul_pos hr0 hh).le
        linarith
      have h3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg μ0 g0)
      have h4 : r * v * μ ^ 2 ≤ r * M * μ ^ 2 := by gcongr
      have h5 : μ * g * (0.99 * (r * P.h)) = 0.99 * 4 * (r * M * μ ^ 2) := by
        have : μ * g * (0.99 * (r * P.h)) = 0.99 * r * μ * (P.h * g) := by ring
        rw [this, ← μM]; ring
      have h6 : 3 * (M * μ ^ 2) ≤ r * (M * μ ^ 2) := by have := P.r3'; gcongr
      have h7 : 0 ≤ M * μ ^ 2 := by positivity
      linarith

/-- the rows other than `i₀` carry no weight -/
theorem one_row (N : Nice δ P) {C : ℝ} (hC : 1 ≤ C) (hR : RB C P) {v j : ℕ} (hv : v ≤ P.n) (hvj : v ≤ j) (hj : j ≤ P.n) (i₀ : Fin r)
    {Q : Finset (Fin r → Finset ℕ)} (hQ : WQ P v Q) {l K q : ℝ} (hl : |l| ≤ 1) (hK : 0 < K) (hq1 : 1 ≤ q)
    (hq : (P.n:ℝ) + 1 ≤ q * (P.n - j + 1)) (h : ∀ A ∈ Q, 1 ≤ K * Real.exp (l * sz j (A i₀))) :
    (Q.card : ℝ) ≤ P.un ^ r * ((4 * C / P.h) ^ r * (q * (K * Real.exp (v * (P.a * l + l ^ 2) + (j - v) * (P.b * l + l ^ 2))))) := by
  obtain ⟨c, T⟩ := P.toPar
  have hh := N.h0
  have hC0 : 0 < C := by linarith
  have hu := P.un_pos
  have hle : P.h ≤ 1 / 100 := N.hle.trans N.d1
  by_cases hQe : Q = ∅
  · rw [hQe, card_empty]; push_cast; positivity
  have hroom := hQ.room N hv (nonempty_iff_ne_empty.mpr hQe)
  classical
  have hx := T.count_rows hv Q hQ.1 hK.le
    (fun i A => Real.exp ((if i = i₀ then l else 0) * sz v A + (if i = i₀ then l else 0) * ((sz j A : ℝ) - sz v A)))
    (fun _ _ => (Real.exp_pos _).le)
    (fun A hA => by
      rw [← Real.exp_sum]
      have e : ∑ i, ((if i = i₀ then l else 0) * (sz v (A i) : ℝ) +
          (if i = i₀ then l else 0) * ((sz j (A i) : ℝ) - sz v (A i))) = l * sz j (A i₀) := by
        rw [sum_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by simp [hi])]
        simp only [ite_true]; ring
      rw [e]
      refine le_trans ?_ (h A hA)
      rw [Real.exp_le_one_iff]
      have h1 : (∑ i, (sz v (A i) : ℝ)) + P.t ≤ v := by exact_mod_cast hQ.2 A hA
      have h2 : Real.log P.ρ * r = P.L := by unfold Dat.L; ring
      rw [h2]
      exact mul_nonpos_of_nonneg_of_nonpos N.L0.le (by linarith))
  refine hx.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.le _)
  obtain ⟨R, hRd⟩ : ∃ R : Fin r → ℝ, R = fun i => rowE P.n P.d P.a P.b v (fun A =>
    Real.exp ((if i = i₀ then l else 0) * sz v A + (if i = i₀ then l else 0) * ((sz j A : ℝ) - sz v A))) := ⟨_, rfl⟩
  have nn : ∀ i : Fin r, 0 ≤ R i := fun i => by
    rw [hRd]; exact T.rowE_nonneg v fun _ => (Real.exp_pos _).le
  have hq4 : C * √(4 / P.h) ≤ 4 * C / P.h := by
    have h2 := sqrt_le_self' (show 1 ≤ 4 / P.h by rw [le_div_iff₀ hh]; linarith)
    have := mul_le_mul_of_nonneg_left h2 hC0.le
    have e : 4 * C / P.h = C * (4 / P.h) := by ring
    rw [e]; exact this
  have h0 : ∀ i ∈ univ.erase i₀, R i ≤ 4 * C / P.h := fun i hi => by
    have hi := ne_of_mem_erase hi
    have := hR v v le_rfl hv 0 0 (by simp) (by simp) (4 / P.h) hroom
    have h3 : R i ≤ C * √(4 / P.h) := by simpa [hRd, hi] using this
    exact h3.trans hq4
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (v * (P.a * l + l ^ 2) + (j - v) * (P.b * l + l ^ 2)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  have h1 : R i₀ ≤ 4 * C / P.h * (q * X) := by
    have := hR v j hvj hj l l hl hl q hq
    have h3 : R i₀ ≤ C * √q * X := by rw [hX]; simpa [hRd] using this
    refine h3.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ X0.le
    have h4 := sqrt_le_self' hq1
    have h5 : C ≤ 4 * C / P.h := by rw [le_div_iff₀ hh]; nlinarith
    exact mul_le_mul h5 h4 (Real.sqrt_nonneg _) (by positivity)
  have hprod : ∏ i, R i ≤ (4 * C / P.h) ^ r * (q * X) := by
    rw [← mul_prod_erase univ R (mem_univ i₀)]
    have h3 : ∏ i ∈ univ.erase i₀, R i ≤ (4 * C / P.h) ^ (r - 1) := by
      refine (prod_le_prod₀ (fun i _ => nn i) h0).trans (le_of_eq ?_)
      rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have e : (4 * C / P.h) ^ r = 4 * C / P.h * (4 * C / P.h) ^ (r - 1) := by
      rw [← pow_succ']; congr 1; have := P.r3; omega
    rw [e]
    calc _ ≤ 4 * C / P.h * (q * X) * (4 * C / P.h) ^ (r - 1) :=
          mul_le_mul h1 h3 (prod_nonneg fun i _ => nn i) (by positivity)
      _ = _ := by ring
  have hRi : ∀ i, rowE P.n P.d P.a P.b v (fun A =>
    Real.exp ((if i = i₀ then l else 0) * sz v A + (if i = i₀ then l else 0) * ((sz j A : ℝ) - sz v A))) = R i := fun i => by rw [hRd]
  simp only [hRi]
  rw [← hX]
  calc _ ≤ K * ((4 * C / P.h) ^ r * (q * X)) := mul_le_mul_of_nonneg_left hprod hK.le
    _ = _ := by ring

/-- one row with a late own witness -/
theorem tail_high (N : Nice δ P) {C : ℝ} (hC : 1 ≤ C) (hR : RB C P) {v j : ℕ} (hv : v ≤ P.n) (hj : j ≤ P.n) (i₀ : Fin r)
    {Q : Finset (Fin r → Finset ℕ)} (hQ : WQ P v Q) {T : ℝ} (T0 : 0 < T) (hvT : (v:ℝ) ≤ P.w + T / 8) (hjT : P.w + T ≤ j)
    (h : ∀ A ∈ Q, r * sz j (A i₀) + P.t ≤ j) :
    (Q.card : ℝ) ≤ P.un ^ r * ((4 * C / P.h) ^ r * ((j + 1) * Real.exp (-(P.h ^ 2 * (j - P.w) ^ 2 / (10 * j))))) := by
  have hh := N.h0
  have w0 := N.w0
  have hr0 := P.r0
  have hr := P.r3'
  have hle : P.h ≤ 1 / 100 := N.hle.trans N.d1
  have j0 : (0:ℝ) < j := by linarith
  have hvj' : (v:ℝ) ≤ j := by linarith
  have hvj : v ≤ j := by exact_mod_cast hvj'
  have hjn : (j:ℝ) ≤ P.n := by exact_mod_cast hj
  obtain ⟨g, hg⟩ : ∃ g, g = (j:ℝ) - P.w := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = P.h * g / (4 * j) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have μM : 4 * j * μ = P.h * g := by rw [hμ]; field_simp
  have μh : μ ≤ 1 := by
    rw [hμ, div_le_one (by positivity)]
    have : P.h * g ≤ 1 * g := mul_le_mul_of_nonneg_right (by linarith) g0.le
    linarith
  have key := one_row N hC hR hv hvj hj i₀ hQ (l := -μ) (K := Real.exp (μ * ((j - P.t) / r))) (q := j + 1)
    (by rw [abs_neg, abs_of_nonneg μ0]; exact μh) (Real.exp_pos _) (by linarith)
    (by have := mul_nonneg j0.le (sub_nonneg.mpr hjn); linarith) (fun A hA => by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 : (r:ℝ) * sz j (A i₀) + P.t ≤ j := by exact_mod_cast h A hA
      have h2 : (sz j (A i₀) : ℝ) ≤ (j - P.t) / r := by rw [le_div_iff₀ hr0]; linarith
      have := mul_le_mul_of_nonneg_left h2 μ0
      linarith)
  refine key.trans ?_
  have hu := P.un_pos
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)) (by positivity)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have e0 : P.h ^ 2 * (j - P.w) ^ 2 / (10 * j) = 1.6 * (j * μ ^ 2) := by
    rw [← hg, hμ]; field_simp; ring
  rw [e0]
  have e1 : P.t / r = P.w * (1 / r - P.a) := by have := P.wt; field_simp; linarith
  have e2 : μ * ((j - P.t) / r) + (v * (P.a * -μ + (-μ) ^ 2) + (j - v) * (P.b * -μ + (-μ) ^ 2)) =
      μ * ((1 / r - P.a) * (v - P.w) - (P.b - 1 / r) * (j - v)) + j * μ ^ 2 := by
    have : ((j:ℝ) - P.t) / r = j / r - P.w * (1 / r - P.a) := by rw [← e1]; ring
    rw [this]; ring
  rw [e2]
  have h1 : (1 / r - P.a) * (v - P.w) ≤ 1.01 * P.h * (g / 8) := by
    have h2 : (1 / r - P.a) * (v - P.w) ≤ (1 / r - P.a) * (g / 8) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      have := N.a1; have : 0 ≤ (1 - δ) * P.h := mul_nonneg (by linarith [N.d1]) hh.le
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_right (N.a2.trans ?_) (by linarith))
    exact mul_le_mul_of_nonneg_right (by linarith [N.d1]) hh.le
  have h2 : 0.99 * P.h * (7 / 8 * g) ≤ (P.b - 1 / r) * (j - v) := by
    refine mul_le_mul (le_trans ?_ N.b1) (by linarith) (by linarith) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith [N.d1]) hh.le
    · have := N.b1; have : 0 ≤ (1 - δ) * P.h := mul_nonneg (by linarith [N.d1]) hh.le
      linarith
  have h3 : (1 / r - P.a) * (v - P.w) - (P.b - 1 / r) * (j - v) ≤ -(0.7 * (P.h * g)) := by
    have : 0 < P.h * g := mul_pos hh g0
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 μ0
  rw [← μM] at h4
  have h5 : 0 ≤ j * μ ^ 2 := by positivity
  linarith

/-- one row with many labels below `m` -/
theorem tail_size (N : Nice δ P) {C : ℝ} (hC : 1 ≤ C) (hR : RB C P) {v m : ℕ} (hm : m ≤ P.n) (i₀ : Fin r)
    {Q : Finset (Fin r → Finset ℕ)} (hQ : WQ P v Q) {T : ℝ} (T0 : 0 < T) (Tw : T ≤ P.w / 4) (hv1 : P.w - T / 8 ≤ v) (hvT : (v:ℝ) ≤ P.w + T / 8)
    (hmT : P.w + T ≤ m) (hmT' : (m:ℝ) ≤ P.w + 2 * T) (h : ∀ A ∈ Q, P.x m + 4 * (P.h * T) ≤ sz m (A i₀)) :
    (Q.card : ℝ) ≤ P.un ^ r * ((4 * C / P.h) ^ r * (8 * Real.exp (-(P.h ^ 2 * T ^ 2 / (10 * P.w))))) := by
  have hh := N.h0
  have w0 := N.w0
  have w100 := N.w100
  have hr0 := P.r0
  have hle : P.h ≤ 1 / 100 := N.hle.trans N.d1
  have hvm' : (v:ℝ) ≤ m := by linarith
  have hvm : v ≤ m := by exact_mod_cast hvm'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = P.h * T / (2 * P.w) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have μM : 2 * P.w * μ = P.h * T := by rw [hμ]; field_simp
  have μh : μ ≤ 1 := by
    rw [hμ, div_le_one (by positivity)]
    have : P.h * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith) T0.le
    linarith
  have hroom : (P.n:ℝ) + 1 ≤ 8 * (P.n - m + 1) := by
    have h1 := N.wn
    have h2 : (1 / 2 + δ) * P.n ≤ 0.51 * P.n := mul_le_mul_of_nonneg_right (by linarith [N.d1]) P.n0.le
    linarith [P.n0]
  have key := one_row N hC hR (hvm.trans hm) hvm hm i₀ hQ (l := μ) (K := Real.exp (-(μ * (P.x m + 4 * (P.h * T))))) (q := 8)
    (by rw [abs_of_nonneg μ0]; exact μh) (Real.exp_pos _) (by norm_num) hroom (fun A hA => by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left (h A hA) μ0
      linarith)
  refine key.trans ?_
  have hu := P.un_pos
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)) (by positivity)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have e0 : P.h ^ 2 * T ^ 2 / (10 * P.w) = 0.4 * (P.w * μ ^ 2) := by rw [hμ]; field_simp; ring
  rw [e0]
  have e1 : P.t / r = P.w * (1 / r - P.a) := by have := P.wt; field_simp; linarith
  have e2 : -(μ * (P.x m + 4 * (P.h * T))) + (v * (P.a * μ + μ ^ 2) + (m - v) * (P.b * μ + μ ^ 2)) =
      μ * ((1 / r - P.a) * (P.w - v) + (P.b - 1 / r) * (m - v) - 4 * (P.h * T)) + m * μ ^ 2 := by
    have : P.x m = m / r - P.w * (1 / r - P.a) := by rw [← e1]; unfold Dat.x; ring
    rw [this]; ring
  rw [e2]
  have h1 : (1 / r - P.a) * (P.w - v) ≤ 1.01 * P.h * (T / 8) := by
    have h2 : (1 / r - P.a) * (P.w - v) ≤ (1 / r - P.a) * (T / 8) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      have := N.a1; have : 0 ≤ (1 - δ) * P.h := mul_nonneg (by linarith [N.d1]) hh.le
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_right (N.a2.trans ?_) (by linarith))
    exact mul_le_mul_of_nonneg_right (by linarith [N.d1]) hh.le
  have h2 : (P.b - 1 / r) * (m - v) ≤ 1.01 * P.h * (17 / 8 * T) := by
    refine mul_le_mul (N.b2.trans ?_) (by linarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [N.d1]) hh.le
  have h3 : (1 / r - P.a) * (P.w - v) + (P.b - 1 / r) * (m - v) - 4 * (P.h * T) ≤ -(1.6 * (P.h * T)) := by
    have : 0 < P.h * T := mul_pos hh T0
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 μ0
  have h7 : μ * -(1.6 * (P.h * T)) = -(3.2 * (P.w * μ ^ 2)) := by rw [← μM]; ring
  rw [h7] at h4
  have h5 : m * μ ^ 2 ≤ 1.5 * P.w * μ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h6 : 0 ≤ P.w * μ ^ 2 := by positivity
  linarith

end Corner
