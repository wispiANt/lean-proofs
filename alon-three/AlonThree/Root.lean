module

public import AlonThree.Result
public import AlonThree.Trials
public import AlonThree.Embed

@[expose] public section

/-! # Closing the recursion at the root

Fix the initial stage before the final order. This makes both erasure
rates uniform in the order, even when the two types of objects have
different rates.
-/

namespace AlonThree.Plan
open Finset Filter

private theorem mixed_cover {X P : Type} [DecidableEq X] [DecidableEq P]
    {p q r : ℝ} (t : MixedTrial X P p q) (hr : 0 < r) (hp : r ≤ p) (hq : r ≤ q)
    (T : Finset (X ⊕ P)) :
    r ^ T.card ≤ ∑ i with T ⊆ (t.sites i).disjSum (t.slots i), t.w i := by
  simp only [subset_disjSum, t.cover]
  conv_lhs => rw [← card_toLeft_add_card_toRight (u := T), pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hr.le hp _) (pow_le_pow_left₀ hr.le hq _)
    (by positivity) (pow_nonneg (hr.le.trans hp) _)

namespace Result
variable {d p q r : ℝ} {v y n z Z : ℕ} {a : Stage d v} (R : Result a p q y n z)

theorem erasure (hr : 0 < r) (hr' : r ≤ 1) (hp : r ≤ p) (hq : r ≤ q) (hz : z ≤ Z) :
    Nonempty (ErasureBound (R.F.fill a.G) r (1/2^Z)) := by
  apply R.F.erasure_bound a.A R.cap hr hr'
    (fun i => (R.trial.sites i).disjSum (R.trial.slots i)) R.trial.w R.trial.nonneg
    (mixed_cover R.trial hr hp hq) R.bad
  · refine R.small.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div, neg_mul, mul_comm, ← mul_div_assoc, mul_one]
    exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hz))
  · intro i hi
    simpa using R.success i hi

theorem optimum (hm : 0 < Fintype.card (Frame.Site R.X R.P a.V)) :
    (R.F.fill a.G).indepNum = R.k := by
  have hlt : (∑ i ∈ R.bad, R.trial.w i) < 1 :=
    R.small.trans_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (by exact_mod_cast hm)) (by positivity)))
  obtain ⟨i,hi⟩ : ∃ i, i ∉ R.bad := by
    by_contra! h
    have eq : R.bad = univ := eq_univ_of_forall h
    rw [eq, R.trial.total] at hlt
    exact lt_irrefl _ hlt
  exact (R.F.fill_success a.A R.cap _ _ (R.success i hi)).1

def color : Frame.Site R.X R.P a.V → Fin 3 :=
  Sum.elim R.col (fun u => a.A.color u.2)

theorem color_proper : ∀ ⦃x y⦄, (R.F.fill a.G).Adj x y → R.color x ≠ R.color y := by
  intro x y h
  cases x <;> cases y
  · exact R.proper h
  · exact R.contact _ _ _ h
  · exact (R.contact _ _ _ h).symm
  · exact a.A.proper h.2

theorem color_balanced : Descent.Balanced R.color := by
  apply Descent.balanced_sum R.balanced
  intro i j
  simp only [card_filter, Fintype.sum_sigma]
  simp only [← card_filter, a.A.balanced i j]

end Result

private theorem slack_bound {ε : ℝ} {v n : ℕ} (hv : (1/2 : ℝ)^v < ε)
    (hn : (2:ℕ)^v ≤ n) :
    (slack v (Nat.log 2 n) : ℝ) ≤ ε*n := by
  have hy := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h : slack v (Nat.log 2 n) * (2:ℕ)^v ≤ n := by
    unfold slack
    rw [← pow_add,Nat.sub_add_cancel hy]
    exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hn))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg n))
  rw [div_pow, one_pow, mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- A fixed root with uniformly bounded failure exponent at every
sufficiently large order suffices, provided the root scale can be chosen
arbitrarily large to absorb rounding in the density. -/
theorem construction (c d : ℝ) (hd : max c (1/3) < d) (below : d < 1/2)
    (h : ∀ N, ∃ v ≥ N, ∃ (a : Stage d v) (p q : ℝ) (Z : ℕ),
      0 < p ∧ 0 < q ∧ ∀ᶠ n : ℕ in atTop,
        ∃ z ≤ Z, Nonempty (Result a p q (Nat.log 2 n) n z)) : Construction c := by
  let ε := (d - max c (1/3))/2
  have he : 0 < ε := half_pos (sub_pos.mpr hd)
  have third : (1:ℝ)/3 ≤ max c (1/3) := le_max_right _ _
  have hd' : 0 < d-ε := by unfold ε; linarith
  have small : ε ≤ 1/2 := by unfold ε; linarith
  have margin : max c (1/3) < (d-ε)*(1-ε) := by
    have h' := mul_lt_mul_of_pos_right (show d-ε < 1 by linarith) he
    unfold ε at *
    linarith
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨v,hv,a,p,q,Z,hp,hq,ok⟩ := h (max 1 N)
  have cut := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num) (le_of_max_le_right hv)).trans_lt hN
  let r := min (min p q) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  refine construction_of_margin c (d-ε) ε r (1/2^Z) hd' small margin hr hr' (by positivity) ?_
  filter_upwards [ok,eventually_ge_atTop ((2:ℕ)^v)] with n hn nv
  obtain ⟨z,hz,⟨R⟩⟩ := hn
  have two : 2 ≤ n := (show 2 ≤ (2:ℕ)^v by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_max_le_left hv)).trans nv
  have hm : 0 < Fintype.card (Frame.Site R.X R.P a.V) :=
    lt_of_lt_of_le (by positivity) (R.fits.half (root_window (le_of_max_le_left hv) two))
  refine ⟨Frame.Site R.X R.P a.V, inferInstance, inferInstance, R.F.fill a.G, R.color,
    R.color_proper, R.color_balanced, R.fits.upper, ?_, ?_, R.erasure hr hr'.le
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hz⟩
  · have lo : (n:ℝ) ≤ Fintype.card (Frame.Site R.X R.P a.V) + (slack v (Nat.log 2 n) : ℝ) :=
      by exact_mod_cast R.fits.lower
    linarith only [lo, slack_bound cut nv]
  · rw [R.optimum hm]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr R.fits.upper) hd'.le).trans_lt ?_
    linarith only [R.fits.dense, slack_bound cut nv]

end AlonThree.Plan
