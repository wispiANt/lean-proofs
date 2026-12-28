module

public import FixedProof.Packets.Grid

@[expose] public section

/-!
# The word at time zero, given the word at another time

For functions `ℓ_p` of single letters, the conditional mean of `Σ (ℓ_p(Y(0,0)) - ℓ_p(Y(0,u)))` given `Y(0,u)` is
`Σ k_p`, a sum of independent small terms with mean close to `s · cov(V, ℓ)`.
-/

open Finset LastTools

namespace Packets

/-- a packet rarely changes a letter between the times `0` and `u` -/
lemma change_abs {r N : ℕ} [NeZero r] {η a : ℝ} {v : Fin r → ℝ} (h : Small r N η a v) (j : Fin r) (u : ℤ) {f : Fin r → ℝ} {m : ℝ}
    (hf : ∀ i, |f i| ≤ m) : ∑ ω : Out r N, wt η v ω * |f (ω.1 j) - f (rd j 0 u ω)| ≤ 4 * a * m * (η * |(u : ℝ)|) := by
  have hr1 : 1 ≤ r := by have := h.hr; omega
  have ha := h.a_nonneg; have hη := h.hη
  have hm : 0 ≤ m := (abs_nonneg _).trans (hf 0)
  have hfac : (0 : ℝ) < r.factorial := by linarith [h.fact_ge]
  rw [sum_wt', inv_mul_le_iff₀ hfac]
  refine (sum_le_card_nsmul _ _ (4 * a * m * (η * |(u : ℝ)|)) fun π _ => ?_).trans (by simp [Fintype.card_perm])
  simp only [rd_none, sub_self, abs_zero, sub_zero, zero_add]
  have b : ∀ q : Fin r × Slot N, η * rate v π q.1 q.2 * |f (π j) - f (rd j 0 u (π, some q))| ≤
      if q.1 = j then (if ¬(Sees u q.2 ↔ Sees 0 q.2) then η * (2 * a) * (2 * m) else 0) else 0 := by
    intro q
    have h1 := rate_nonneg hr1 v π q.1 q.2; have h2 := rate_le hr1 h.ha π q.1 q.2
    rw [rd_some]; simp only [not_sees_zero, and_false, ite_false, iff_false, not_not]
    by_cases c : q.1 = j
    · by_cases c2 : Sees u q.2
      · rw [ite_eq_left ⟨c, c2⟩, ite_eq_left c, ite_eq_left c2]
        have : |f (π j) - f (π (j + 1))| ≤ 2 * m := (abs_sub _ _).trans (by linarith [hf (π j), hf (π (j + 1))])
        gcongr
      · rw [ite_eq_right fun h => c2 h.2, ite_eq_left c, ite_eq_right c2]; simp
    · rw [ite_eq_right fun h => c h.1, ite_eq_right c]; simp
  refine (sum_le_sum fun q _ => b q).trans ?_
  rw [Fintype.sum_prod_type]
  simp only
  rw [Fintype.sum_eq_single j fun x hx => by simp [hx]]
  simp only [ite_true]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h3 := card_sees (N := N) u 0
  have h4 : (((univ : Finset (Slot N)).filter fun s : Slot N => ¬(Sees u s ↔ Sees 0 s)).card : ℝ) ≤ |(u : ℝ)| := by
    calc _ ≤ ((u - 0).natAbs : ℝ) := by exact_mod_cast h3
      _ = |(u : ℝ)| := by rw [sub_zero, Nat.cast_natAbs, Int.cast_abs]
  calc _ ≤ |(u : ℝ)| * (η * (2 * a) * (2 * m)) := by gcongr
    _ = _ := by ring

namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- conditional mean of a function of the outcome of a packet, times the density -/
noncomputable def ka (j : Fin r) (u : ℤ) (p : X.ι) (Φ : Out r X.N → ℝ) (c : Fin r) : ℝ :=
  r * ∑ ω, if rd j 0 u ω = c then wt X.η (X.v p) ω * Φ ω else 0

/-- **Lifting** -/
lemma lift (j : Fin r) {u : ℤ} (hu : u ∈ X.win) (p : X.ι) (Φ : Out r X.N → ℝ) (G : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => Φ (ω p) * G (X.Y j 0 u ω)) =
      um fun x => X.A (X.η * u) x * G x * (X.ka j u p Φ (x p) / (1 - X.η * u * X.v p (x p))) := by
  have hr := X.r3
  have hu' := win_N hu
  set W : X.ι → Out r X.N → ℝ := fun q ω => wt X.η (X.v q) ω * if q = p then Φ ω else 1 with hW
  have e1 : X.E (fun ω => Φ (ω p) * G (X.Y j 0 u ω)) = ∑ ω : X.ι → Out r X.N, (∏ q, W q (ω q)) * G (fun q => rd j 0 u (ω q)) := by
    unfold E EW imean
    refine sum_congr rfl fun ω _ => ?_
    simp only [hW]; rw [prod_mul_distrib, prod_ite_eq' univ p fun q => Φ (ω q)]
    simp only [mem_univ, ite_true]; rw [mul_assoc]; rfl
  rw [e1, ← sum_push (fun ω : X.ι → Out r X.N => ∏ q, W q (ω q)) (fun ω q => rd j 0 u (ω q)) G]
  refine sum_congr rfl fun x _ => ?_
  rw [← push_prod W (rd (N := X.N) j 0 u) x]
  have hs := X.range_le (X.win_s hu)
  have h0 : (0 : ℝ) < 1 - X.η * u * X.v p (x p) := by linarith [(abs_le.1 (X.sv_le hs p (x p))).2]
  have e2 : ∀ q, push (W q) (rd (N := X.N) j 0 u) (x q) =
      1 / (r : ℝ) * (1 - X.η * u * X.v q (x q)) * if q = p then X.ka j u p Φ (x p) / (1 - X.η * u * X.v p (x p)) else 1 := by
    intro q
    by_cases hq : q = p
    · subst hq
      rw [ite_eq_left rfl]
      have : push (W q) (rd (N := X.N) j 0 u) (x q) = ∑ ω, if rd j 0 u ω = x q then wt X.η (X.v q) ω * Φ ω else 0 := by
        unfold push; simp only [hW, ite_true]
      rw [this]; unfold ka; field_simp
    · rw [ite_eq_right hq]
      have : W q = wt X.η (X.v q) := by funext ω; simp only [hW]; rw [ite_eq_right hq, mul_one]
      rw [this, push_rd (X.sm q) (by simp) hu', law]; push_cast; rw [sub_zero]; ring
  rw [prod_congr rfl fun q _ => e2 q, prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ p fun _ => X.ka j u p Φ (x p) / (1 - X.η * u * X.v p (x p))]
  simp only [mem_univ, ite_true]; unfold A; ring

section
variable (l : X.ι → Fin r → ℝ)

/-- size of the function of a letter -/
noncomputable def ml (p : X.ι) : ℝ := √(∑ j, l p j ^ 2)
/-- the change of a letter -/
noncomputable def ch (j : Fin r) (u : ℤ) (p : X.ι) (ω : Out r X.N) : ℝ := l p (ω.1 j) - l p (rd j 0 u ω)
/-- its conditional mean -/
noncomputable def kk (j : Fin r) (u : ℤ) (p : X.ι) (c : Fin r) : ℝ := X.ka j u p (X.ch l j u p) c / (1 - X.η * u * X.v p c)

/-- covariance with the score -/
noncomputable def cov : ℝ := ∑ p, (∑ j, X.v p j * l p j) / r

lemma ml_nonneg (p : X.ι) : 0 ≤ X.ml l p := Real.sqrt_nonneg _
lemma l_le (p : X.ι) (j : Fin r) : |l p j| ≤ X.ml l p :=
  Real.abs_le_sqrt (single_le_sum (f := fun j => l p j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
lemma ml_sq (p : X.ι) : X.ml l p ^ 2 = ∑ j, l p j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma ka_le (j : Fin r) (u : ℤ) (p : X.ι) (c : Fin r) : |X.ka j u p (X.ch l j u p) c| ≤ 4 * r * X.a p * X.ml l p * |X.η * u| := by
  have hr := X.r3
  unfold ka; rw [abs_mul, Nat.abs_cast]
  have h1 := change_abs (X.sm p) j u (X.l_le l p)
  have h2 : |∑ ω, if rd j 0 u ω = c then wt X.η (X.v p) ω * X.ch l j u p ω else 0| ≤
      ∑ ω : Out r X.N, wt X.η (X.v p) ω * |l p (ω.1 j) - l p (rd j 0 u ω)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
    have := (X.sm p).wt_nonneg ω
    split_ifs
    · rw [abs_mul, abs_of_nonneg this]; rfl
    · rw [abs_zero]; positivity
  rw [abs_mul, abs_of_pos X.η_pos]
  calc _ ≤ r * (4 * X.a p * X.ml l p * (X.η * |(u : ℝ)|)) := by gcongr; exact h2.trans h1
    _ = _ := by ring

lemma ka_sum (j : Fin r) {u : ℤ} (hu : |u| ≤ X.N) (p : X.ι) : ∑ c, X.ka j u p (X.ch l j u p) c = X.η * u * ∑ i, X.v p i * l p i := by
  have hr := X.r3
  unfold ka; rw [← mul_sum, sum_comm]
  have e : ∀ ω : Out r X.N, (∑ c, if rd j 0 u ω = c then wt X.η (X.v p) ω * X.ch l j u p ω else 0) =
      wt X.η (X.v p) ω * l p (rd j 0 0 ω) - wt X.η (X.v p) ω * l p (rd j 0 u ω) := fun ω => by
    rw [sum_ite_eq]; simp only [mem_univ, ite_true]; unfold ch; rw [rd_zero]; ring
  simp only [e]
  rw [sum_sub_distrib, sum_rd (by have := X.hr; omega) X.η (X.v0 p) j (by simp) (by simp),
    sum_rd (by have := X.hr; omega) X.η (X.v0 p) j (by simp) hu, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast; field_simp; ring

lemma kk_bound (j : Fin r) {u : ℤ} (hu : u ∈ X.win) (p : X.ι) (c : Fin r) :
    |X.kk l j u p c| ≤ 6 * r * X.a p * X.ml l p * |X.η * u| ∧
    |X.kk l j u p c - X.ka j u p (X.ch l j u p) c| ≤ 6 * r * X.a p ^ 2 * X.ml l p * (X.η * u) ^ 2 := by
  have hr := X.r3; have ha := X.a_nonneg p; have hm := X.ml_nonneg l p
  have hs := X.sv_le (X.range_le (X.win_s hu)) p c
  have h0 : 3 / 4 ≤ 1 - X.η * u * X.v p c := by linarith [(abs_le.1 hs).2]
  have h1 := X.ka_le l j u p c
  have h2 : |X.kk l j u p c| ≤ 6 * r * X.a p * X.ml l p * |X.η * u| := by
    unfold kk; rw [abs_div, abs_of_pos (by linarith : 0 < 1 - X.η * u * X.v p c), div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have : 0 ≤ r * X.a p * X.ml l p * |X.η * u| := by positivity
    nlinarith
  refine ⟨h2, ?_⟩
  have e : X.kk l j u p c - X.ka j u p (X.ch l j u p) c = X.kk l j u p c * (X.η * u * X.v p c) := by
    have : X.ka j u p (X.ch l j u p) c = X.kk l j u p c * (1 - X.η * u * X.v p c) := by unfold kk; field_simp [(by linarith : 1 - X.η * u * X.v p c ≠ 0)]
    rw [this]; ring
  rw [e, abs_mul, abs_mul (X.η * u)]
  calc _ ≤ 6 * r * X.a p * X.ml l p * |X.η * u| * (|X.η * u| * X.a p) := by gcongr; exact X.v_le p c
    _ = 6 * r * X.a p ^ 2 * X.ml l p * |X.η * u| ^ 2 := by ring
    _ = _ := by rw [sq_abs]

lemma cov_le : |X.cov l| ≤ √(∑ p, X.ml l p ^ 2) := by
  have hr := X.r3
  refine Real.abs_le_sqrt ?_
  have h1 : ∀ p, ((∑ j, X.v p j * l p j) / r) ^ 2 ≤ (X.a p ^ 2 / r ^ 2) * X.ml l p ^ 2 := fun p => by
    have := sum_mul_sq_le_sq_mul_sq univ (X.v p) (l p)
    rw [X.a_sq, X.ml_sq, div_pow, div_mul_eq_mul_div]; gcongr
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun p _ => by positivity) (fun p _ => sq_nonneg _) fun p _ => h1 p).trans ?_
  rw [← sum_div, X.sum_a_sq]
  have : (r : ℝ) / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) this

/-- the fluctuation of the conditional mean -/
noncomputable def Fl (j : Fin r) (u : ℤ) (x : X.ι → Fin r) : ℝ := ∑ p, X.kk l j u p (x p) - X.η * u * X.cov l

theorem Fl_sq (j : Fin r) {u : ℤ} (hu : u ∈ X.win) :
    um (fun x => X.Fl l j u x ^ 2) ≤ (9 * r ^ 3 * X.τ * (|X.η * u| + (X.η * u) ^ 2)) ^ 2 * ∑ p, X.ml l p ^ 2 := by
  have hr := X.r3; have hτ := X.τ_pos
  set s : ℝ := X.η * u with hs
  set S := ∑ p, X.ml l p ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  set μ : X.ι → ℝ := fun p => cmean (fun _ : Fin r => 1 / (r : ℝ)) (X.kk l j u p) with hμ
  have one : ∀ p : X.ι, ∑ _c : Fin r, 1 / (r : ℝ) = 1 := fun p => X.U_isProb.sum_one p
  -- variance
  have v1 : um (fun x => (∑ p, (X.kk l j u p (x p) - μ p)) ^ 2) ≤ 36 * r ^ 4 * X.τ ^ 2 * s ^ 2 * S := by
    have := imean_sq_sum X.U_isProb (fun p c => X.kk l j u p c - μ p) fun p => by
      unfold cmean; simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, one p, one_mul]; exact sub_self _
    refine (show um _ = _ from this).trans_le ?_
    rw [hS, mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h1 : (cmean (fun _ : Fin r => 1 / (r : ℝ)) fun c => (X.kk l j u p c - μ p) ^ 2) ≤ cmean (fun _ : Fin r => 1 / (r : ℝ)) fun c => X.kk l j u p c ^ 2 := by
      have e2 : ∀ c, 1 / (r : ℝ) * (X.kk l j u p c - μ p) ^ 2 = 1 / (r : ℝ) * X.kk l j u p c ^ 2 - 2 * μ p * (1 / (r : ℝ) * X.kk l j u p c) + 1 / (r : ℝ) * μ p ^ 2 :=
        fun c => by ring
      have h3' : ∑ c, 1 / (r : ℝ) * X.kk l j u p c = μ p := rfl
      unfold cmean
      rw [sum_congr rfl fun c _ => e2 c, sum_add_distrib, sum_sub_distrib, ← mul_sum univ _ (2 * μ p), h3', ← sum_mul, one p]
      nlinarith [sq_nonneg (μ p)]
    refine h1.trans ?_
    have h2 : ∀ c, X.kk l j u p c ^ 2 ≤ 36 * r ^ 4 * X.τ ^ 2 * s ^ 2 * X.ml l p ^ 2 := fun c => by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (X.kk_bound l j hu p c).1 2
      rw [sq_abs] at h3
      refine h3.trans ?_
      have h4 := pow_le_pow_left₀ (X.a_nonneg p) (X.a_le p) 2
      calc _ = 36 * r ^ 2 * X.a p ^ 2 * X.ml l p ^ 2 * |s| ^ 2 := by ring
        _ ≤ 36 * r ^ 2 * (r * X.τ) ^ 2 * X.ml l p ^ 2 * |s| ^ 2 := by gcongr
        _ = _ := by rw [sq_abs]; ring
    refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h2 c) (by positivity)).trans ?_
    rw [← sum_mul, one p, one_mul]
  -- mean
  have v2 : (∑ p, μ p - s * X.cov l) ^ 2 ≤ 36 * r ^ 5 * X.τ ^ 2 * s ^ 4 * S := by
    have h1 : ∀ p, |μ p - s * ((∑ i, X.v p i * l p i) / r)| ≤ 6 * r * X.a p ^ 2 * X.ml l p * s ^ 2 := fun p => by
      have e : μ p - s * ((∑ i, X.v p i * l p i) / r) = ∑ c, 1 / (r : ℝ) * (X.kk l j u p c - X.ka j u p (X.ch l j u p) c) := by
        simp only [mul_sub, sum_sub_distrib]; rw [← mul_sum univ (fun c => X.ka j u p (X.ch l j u p) c), X.ka_sum l j (win_N hu)]
        simp only [hμ, cmean]; ring
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun c _ => ?_).trans (by rw [← sum_mul, one p, one_mul])
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / r)]
      exact mul_le_mul_of_nonneg_left (X.kk_bound l j hu p c).2 (by positivity)
    have h2 : |∑ p, μ p - s * X.cov l| ≤ 6 * r * s ^ 2 * (r * X.τ) * ∑ p, X.a p * X.ml l p := by
      unfold cov; rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (h1 p).trans ?_)
      have h3 := X.a_nonneg p; have h4 := X.ml_nonneg l p
      calc _ = 6 * r * s ^ 2 * X.a p * (X.a p * X.ml l p) := by ring
        _ ≤ _ := by gcongr; exact X.a_le p
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    refine h3.trans ?_
    have h4 := sum_mul_sq_le_sq_mul_sq univ X.a (X.ml l)
    rw [X.sum_a_sq] at h4
    calc _ = 36 * r ^ 4 * X.τ ^ 2 * s ^ 4 * (∑ p, X.a p * X.ml l p) ^ 2 := by ring
      _ ≤ 36 * r ^ 4 * X.τ ^ 2 * s ^ 4 * (r * S) := by gcongr
      _ = _ := by ring
  have key : ∀ x, X.Fl l j u x ^ 2 ≤ 2 * (∑ p, (X.kk l j u p (x p) - μ p)) ^ 2 + 2 * (∑ p, μ p - s * X.cov l) ^ 2 := fun x => by
    have : X.Fl l j u x = ∑ p, (X.kk l j u p (x p) - μ p) + (∑ p, μ p - s * X.cov l) := by rw [sum_sub_distrib]; unfold Fl; ring
    rw [this]; nlinarith [sq_nonneg (∑ p, (X.kk l j u p (x p) - μ p) - (∑ p, μ p - s * X.cov l))]
  have fin : um (fun x => X.Fl l j u x ^ 2) ≤ um fun x => 2 * (∑ p, (X.kk l j u p (x p) - μ p)) ^ 2 + 2 * (∑ p, μ p - s * X.cov l) ^ 2 := by
    rw [← sub_nonneg, ← um_sub]; exact um_nonneg fun x => sub_nonneg.2 (key x)
  rw [um_add, um_mul, um_one] at fin
  refine fin.trans ?_
  have p1 : (r : ℝ) ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p2 : (r : ℝ) ^ 5 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ 2 * (36 * r ^ 4 * X.τ ^ 2 * s ^ 2 * S) + 2 * (36 * r ^ 5 * X.τ ^ 2 * s ^ 4 * S) := by gcongr
    _ ≤ 2 * (36 * r ^ 6 * X.τ ^ 2 * s ^ 2 * S) + 2 * (36 * r ^ 6 * X.τ ^ 2 * s ^ 4 * S) := by gcongr
    _ = 72 * (r ^ 6 * X.τ ^ 2 * S * (|s| ^ 2 + |s| ^ 4)) := by rw [sq_abs, show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
    _ ≤ 81 * (r ^ 6 * X.τ ^ 2 * S * (|s| + |s| ^ 2) ^ 2) := by
        have : |s| ^ 2 + |s| ^ 4 ≤ (|s| + |s| ^ 2) ^ 2 := by have := abs_nonneg s; nlinarith [pow_nonneg this 3]
        have h5 : r ^ 6 * X.τ ^ 2 * S * (|s| ^ 2 + |s| ^ 4) ≤ r ^ 6 * X.τ ^ 2 * S * (|s| + |s| ^ 2) ^ 2 := by gcongr
        have : 0 ≤ r ^ 6 * X.τ ^ 2 * S * (|s| + |s| ^ 2) ^ 2 := by positivity
        linarith
    _ = _ := by rw [sq_abs]; ring

end
end World
end Packets
