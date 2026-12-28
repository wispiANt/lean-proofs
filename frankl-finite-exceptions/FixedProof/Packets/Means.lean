module

public import FixedProof.Packets.Chain

@[expose] public section

/-!
# Means along the chain of positions, step (5)

`t j = η T_j` is the scaled cutoff of row `j` from the start `0`.
-/

open Finset LastTools
open scoped Fin.NatCast Fin.CommRing

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Fin r → Finset (X.ι → Fin r)}

/-- the scaled cutoff of row `j` -/
noncomputable def t (X : World r) (D : Finset (X.ι → Fin r)) (j : Fin r) (ω : X.Ω) : ℝ := X.η * X.T D j 0 ω

/-- the row `c + n` -/
abbrev rw' (c : Fin r) (n : ℕ) : Fin r := c + (n : Fin r)

/-- one step with a factor `1` or a score -/
lemma step1 (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k : ℕ} (hk : k + 1 < r) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m) :
    |X.η * (X.E fun ω => W ω * X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω) - X.E fun ω => W ω * X.t (D (rw' c k)) (rw' c k) ω| ≤
      cS r * cH r * X.τ := by
  have e : X.η * (X.E fun ω => W ω * X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω) - (X.E fun ω => W ω * X.t (D (rw' c k)) (rw' c k) ω) =
      X.η * X.E fun ω => W ω * 1 * ((X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω : ℝ) - X.T (D (rw' c k)) (rw' c k) 0 ω) := by
    rw [← X.E_mul, ← X.E_mul, ← X.E_sub]; congr 1; funext ω; unfold t; ring
  rw [e, abs_mul, abs_of_pos X.η_pos]
  rcases k with _ | k
  · have := X.τ_pos; have := cS_pos (r := r); have := cH_ge (r := r)
    simp only [H_zero, sub_self, mul_zero, X.E_const, abs_zero]; positivity
  · exact (rand_H h c (by omega)).mean (h _) hW

/-- first moments of the positions -/
lemma mean_H (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m) {k : ℕ} (hk : k < r) :
    |X.η * (X.E fun ω => W ω * X.H D c k ω) - ∑ n ∈ range k, X.E fun ω => W ω * X.t (D (rw' c n)) (rw' c n) ω| ≤
      k * (cS r * cH r * X.τ) := by
  induction k with
  | zero => simp [H_zero, X.E_const]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := step1 h c hk hW
    have e : X.E (fun ω => W ω * X.H D c (k + 1) ω) = X.E (fun ω => W ω * X.H D c k ω) +
        X.E fun ω => W ω * X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω := by
      rw [← X.E_add]; congr 1; funext ω; rw [H_succ]; push_cast; ring
    rw [e, sum_range_succ]
    have := abs_add_le (X.η * (X.E fun ω => W ω * X.H D c k ω) - ∑ n ∈ range k, X.E fun ω => W ω * X.t (D (rw' c n)) (rw' c n) ω)
      (X.η * (X.E fun ω => W ω * X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω) - X.E fun ω => W ω * X.t (D (rw' c k)) (rw' c k) ω)
    refine le_trans (le_of_eq ?_) (this.trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
    · congr 1; ring
    · push_cast; ring

/-- constant of step (5) -/
noncomputable def c5 (r : ℕ) : ℝ := 10 * r ^ 2 * (cS r * (cW * cH r))

lemma c5_pos : 0 < c5 r := by
  have h : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have := cS_pos (r := r); have := cH_ge (r := r); have := cW_pos
  unfold c5; positivity

/-- positions against the cutoff of a later row -/
lemma mean_Ht (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {n : ℕ} (hn : n + 1 < r) {k : ℕ} (hk : k ≤ n) :
    |X.η * (X.E fun ω => X.H D c k ω * X.t (D (rw' c n)) (rw' c n) ω) -
      ∑ m ∈ range k, X.E fun ω => X.t (D (rw' c m)) (rw' c m) ω * X.t (D (rw' c n)) (rw' c n) ω| ≤
      k * (5 * (cS r * (cW * cH r) * X.τ)) := by
  have hη := X.η_pos; have hτ := X.τ_pos; have := cS_pos (r := r); have := cH_ge (r := r); have := cW_pos
  induction k with
  | zero => simp [H_zero, X.E_const]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : |X.η * (X.E fun ω => X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω * X.t (D (rw' c n)) (rw' c n) ω) -
        X.E fun ω => X.t (D (rw' c k)) (rw' c k) ω * X.t (D (rw' c n)) (rw' c n) ω| ≤ 5 * (cS r * (cW * cH r) * X.τ) := by
      rcases k with _ | k
      · have e : X.η * (X.E fun ω => X.T (D (rw' c 0)) (rw' c 0) (X.H D c 0 ω) ω * X.t (D (rw' c n)) (rw' c n) ω) =
            X.E fun ω => X.t (D (rw' c 0)) (rw' c 0) ω * X.t (D (rw' c n)) (rw' c n) ω := by
          rw [← X.E_mul]; congr 1; funext ω; rw [H_zero]; unfold t; ring
        rw [e, sub_self, abs_zero]; positivity
      have e : X.η * (X.E fun ω => X.T (D (rw' c (k + 1))) (rw' c (k + 1)) (X.H D c (k + 1) ω) ω * X.t (D (rw' c n)) (rw' c n) ω) -
          (X.E fun ω => X.t (D (rw' c (k + 1))) (rw' c (k + 1)) ω * X.t (D (rw' c n)) (rw' c n) ω) =
          ∑ u ∈ X.win, X.η * (X.η * X.E fun ω => 1 * X.bet (D (rw' c n)) u (X.Y (rw' c n) 0 u ω) *
            ((X.T (D (rw' c (k + 1))) (rw' c (k + 1)) (X.H D c (k + 1) ω) ω : ℝ) - X.T (D (rw' c (k + 1))) (rw' c (k + 1)) 0 ω)) := by
        rw [← X.E_mul, ← X.E_sub]
        simp only [← X.E_mul]
        rw [← X.E_sum]; congr 1; funext ω
        unfold t
        rw [X.T_eq (D (rw' c n))]; simp only [zero_add]
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by ring
      rw [e]
      have b : ∀ u ∈ X.win, |X.η * (X.η * X.E fun ω => 1 * X.bet (D (rw' c n)) u (X.Y (rw' c n) 0 u ω) *
            ((X.T (D (rw' c (k + 1))) (rw' c (k + 1)) (X.H D c (k + 1) ω) ω : ℝ) - X.T (D (rw' c (k + 1))) (rw' c (k + 1)) 0 ω))| ≤
          (cS r * (cW * cH r) * X.τ) * (X.η * w (X.η * u)) := by
        intro u hu
        have hu' : |u| ≤ X.N := (abs_win hu).trans (by have := M_le (X := X) (k := 0) (by omega); omega)
        have key := (rand_H2 h c (k := k) (n := n) (by omega) hn hu').mean (h (rw' c (k + 1))) (W := 1) (Or.inl rfl)
        simp only [Pi.one_apply] at key
        rw [abs_mul, abs_mul, abs_of_pos hη]
        have hw := w_pos (X.η * u)
        calc _ ≤ X.η * (cS r * (cW * cH r * w (X.η * u) ^ 2) * X.τ) := mul_le_mul_of_nonneg_left key hη.le
          _ ≤ X.η * (cS r * (cW * cH r * w (X.η * u)) * X.τ) := by
              gcongr; exact pow_le_of_le_one hw.le (w_le_one _) (by norm_num)
          _ = _ := by ring
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
      rw [← mul_sum, mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_w hη X.η_le_one _) (by positivity)
    have e : X.E (fun ω => X.H D c (k + 1) ω * X.t (D (rw' c n)) (rw' c n) ω) =
        X.E (fun ω => X.H D c k ω * X.t (D (rw' c n)) (rw' c n) ω) +
        X.E fun ω => X.T (D (rw' c k)) (rw' c k) (X.H D c k ω) ω * X.t (D (rw' c n)) (rw' c n) ω := by
      rw [← X.E_add]; congr 1; funext ω; rw [H_succ]; push_cast; ring
    rw [e, sum_range_succ]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
    · congr 1; ring
    · push_cast; ring

/-- second moments of the positions -/
lemma sq_H (h : ∀ j, X.Test ϑ (D j)) (c : Fin r) {k : ℕ} (hk : k < r) :
    |X.η ^ 2 * (X.E fun ω => (X.H D c k ω : ℝ) ^ 2) - X.E fun ω => (∑ n ∈ range k, X.t (D (rw' c n)) (rw' c n) ω) ^ 2| ≤
      k * (2 * c5 r * X.τ) := by
  have hη := X.η_pos; have hτ := X.τ_pos; have p1 := cS_pos (r := r); have p2 := cH_ge (r := r); have p3 := cW_ge
  have hr := X.r3
  induction k with
  | zero => simp [H_zero, X.E_const]
  | succ k ih =>
    have h1 := ih (by omega)
    set j := rw' c k with hj
    set P : ℝ := cS r * (cW * cH r) * X.τ with hP
    have hP0 : 0 ≤ P := by positivity
    have hP1 : cS r * cH r * X.τ ≤ P := by
      calc cS r * cH r * X.τ = cS r * (1 * cH r) * X.τ := by ring
        _ ≤ _ := by rw [hP]; gcongr
    -- the three differences
    have h2 : |X.η ^ 2 * X.E fun ω => 1 * ((X.T (D j) j (X.H D c k ω) ω : ℝ) ^ 2 - (X.T (D j) j 0 ω : ℝ) ^ 2)| ≤ 3 * P := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < X.η ^ 2)]
      rcases k with _ | k
      · simp only [H_zero, sub_self, mul_zero, X.E_const, abs_zero]; positivity
      · exact ((rand_H h c (by omega)).sq (h _)).trans (by linarith)
    have h3 : |X.η ^ 2 * X.E fun ω => 1 * (X.H D c k ω * ((X.T (D j) j (X.H D c k ω) ω : ℝ) - X.T (D j) j 0 ω))| ≤ 3 * P := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < X.η ^ 2)]
      rcases k with _ | k
      · simp only [H_zero, sub_self, mul_zero, X.E_const, abs_zero]; positivity
      · exact ((rand_H h c (by omega)).mix (h _)).trans (by linarith)
    have h4 := mean_Ht h c hk (le_refl k)
    have e : X.η ^ 2 * (X.E fun ω => (X.H D c (k + 1) ω : ℝ) ^ 2) - (X.E fun ω => (∑ n ∈ range (k + 1), X.t (D (rw' c n)) (rw' c n) ω) ^ 2) =
        (X.η ^ 2 * (X.E fun ω => (X.H D c k ω : ℝ) ^ 2) - X.E fun ω => (∑ n ∈ range k, X.t (D (rw' c n)) (rw' c n) ω) ^ 2) +
        (X.η ^ 2 * X.E fun ω => 1 * ((X.T (D j) j (X.H D c k ω) ω : ℝ) ^ 2 - (X.T (D j) j 0 ω : ℝ) ^ 2)) +
        2 * (X.η ^ 2 * X.E fun ω => 1 * (X.H D c k ω * ((X.T (D j) j (X.H D c k ω) ω : ℝ) - X.T (D j) j 0 ω))) +
        2 * (X.η * (X.E fun ω => X.H D c k ω * X.t (D j) j ω) -
          ∑ m ∈ range k, X.E fun ω => X.t (D (rw' c m)) (rw' c m) ω * X.t (D j) j ω) := by
      simp only [← X.E_mul, ← X.E_sub, ← X.E_add, ← X.E_sum]
      congr 1; funext ω
      rw [sum_range_succ, H_succ, ← sum_mul]; unfold t; push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))).trans ?_)
    have hkr : (k : ℝ) ≤ r := by exact_mod_cast (by omega : k ≤ r)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have a1 : k * (5 * P) ≤ r * (5 * P) := by gcongr
    have a2 : c5 r * X.τ = 10 * r ^ 2 * P := by rw [hP]; unfold c5; ring
    have a3 : (9 + 10 * r) * P ≤ 20 * r ^ 2 * P := by gcongr; nlinarith
    push_cast; nlinarith

/-- the backward cutoff of row `j` -/
def J (X : World r) (D : Finset (X.ι → Fin r)) (j : Fin r) (ω : X.Ω) : ℤ := -cnt X.B X.L fun u => X.Y j (-u) 0 ω ∈ D

lemma win_N {u : ℤ} (hu : u ∈ X.win) : |u| ≤ X.N :=
  (abs_win hu).trans (by have := X.hr; have := M_le (X := X) (k := 0) (by omega); omega)

lemma Test.J_sq {D : Finset (X.ι → Fin r)} (h : X.Test ϑ D) (j : Fin r) :
    X.E (fun ω => (X.J D j ω : ℝ) ^ 2) = X.E fun ω => (X.T D j 0 ω : ℝ) ^ 2 := by
  have e1 : X.E (fun ω => (X.J D j ω : ℝ) ^ 2) = X.E fun ω => ∑ u ∈ X.win, (2 * u - 1) * X.bet D u (X.Y j (-u) 0 ω) :=
    X.E_congr fun ω hω => by
      unfold J; push_cast; rw [neg_sq]
      exact cnt_sq fun _ _ hu => h.mono _ _ fun p => rd_left X.η_pos X.r2 (hω p) j (by omega) 0
  have e2 : X.E (fun ω => (X.T D j 0 ω : ℝ) ^ 2) = X.E fun ω => ∑ u ∈ X.win, (2 * u - 1) * X.bet D u (X.Y j 0 (0 + u) ω) :=
    X.E_congr fun ω hω => h.T_sq j 0 hω
  rw [e1, e2, X.E_sum, X.E_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [X.E_mul, X.E_mul]
  congr 1
  exact X.word_shift j j (by rw [abs_neg]; exact win_N hu) (by simp) (by simp) (by rw [zero_add]; exact win_N hu) (by ring) _

/-- means of the backward cutoff -/
lemma Test.J_mean {D : Finset (X.ι → Fin r)} (h : X.Test ϑ D) (j : Fin r) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m) :
    |X.η * (X.E fun ω => W ω * X.J D j ω) + X.E fun ω => W ω * X.t D j ω| ≤ c5 r * X.τ := by
  have hη := X.η_pos; have hτ := X.τ_pos; have p1 := cC_pos (r := r); have p3 := cW_ge; have p2 := cH_ge (r := r)
  have e : X.η * (X.E fun ω => W ω * X.J D j ω) + (X.E fun ω => W ω * X.t D j ω) =
      -∑ u ∈ X.win, X.η * X.E fun ω => W ω * (1 * (X.bet D u (X.Y j (-u) 0 ω) - X.bet D u (X.Y j 0 u ω))) := by
    simp only [← X.E_mul]
    rw [← X.E_add, ← X.E_sum, ← X.E_neg]; congr 1; funext ω
    have e1 : (X.J D j ω : ℝ) = -∑ u ∈ X.win, X.bet D u (X.Y j (-u) 0 ω) := by
      unfold J; push_cast; rw [cnt_eq_sum]; rfl
    rw [e1]; unfold t; rw [X.T_eq]; simp only [zero_add]
    rw [mul_neg, mul_neg, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [e, abs_neg]
  have ho : Obs (∅ : Finset (Fin r)) (fun _ => 0) ∅ j (j + 1) :=
    ⟨by simp, by simp, by simp, by simp, (add_one_ne X.r2 j).symm⟩
  have b : ∀ u ∈ X.win, |X.η * X.E fun ω => W ω * (1 * (X.bet D u (X.Y j (-u) 0 ω) - X.bet D u (X.Y j 0 u ω)))| ≤
      2 * cC r * cW * X.τ * (X.η * w (X.η * u)) := by
    intro u hu
    have key := X.cmpA ho (x := 0) (y := u) (x' := -u) (y' := 0) (by simp) (win_N hu) (by rw [abs_neg]; exact win_N hu) (by simp)
      (by ring) (H := 2 * |(u : ℝ)|) (by rw [Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; simp; linarith)
      (F := fun _ => 1) (fun _ _ _ => rfl) (X.bet D u)
    have h2 := h.norm j (x := 0) (y := u) (by simp) (win_N hu) (u := u) (by ring)
    have hw := w_pos (X.η * u)
    have key2 : |X.E fun ω => W ω * (1 * (X.bet D u (X.Y j (-u) 0 ω) - X.bet D u (X.Y j 0 u ω)))| ≤
        cC r * (X.τ * X.η * (2 * |(u : ℝ)|)) * (√(X.E fun _ => (1 : ℝ) ^ 2) * √(X.E fun ω => X.bet D u (X.Y j 0 u ω) ^ 2)) := by
      rcases hW with rfl | ⟨m, rfl⟩
      · simpa only [Pi.one_apply, one_mul] using key.1
      · exact key.2 m
    rw [abs_mul, abs_of_pos hη]
    have h3 := abs_mul_w (X.η * u); rw [abs_mul, abs_of_pos hη] at h3
    have h4 : √cW ≤ cW := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    calc _ ≤ X.η * (cC r * (X.τ * X.η * (2 * |(u : ℝ)|)) * (1 * (cW * w (X.η * u) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (key2.trans ?_) hη.le
          rw [X.E_const]; norm_num
          have := h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ w (X.η * u) ^ 2))
          gcongr
      _ = 2 * cC r * cW * X.τ * (X.η * w (X.η * u)) * (X.η * |(u : ℝ)| * w (X.η * u)) := by ring
      _ ≤ 2 * cC r * cW * X.τ * (X.η * w (X.η * u)) * 1 := by gcongr
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
  rw [← mul_sum]
  have h5 := sum_w hη X.η_le_one X.win
  have hr := X.r3
  have h6 : 1 ≤ √cW := Real.one_le_sqrt.2 p3
  calc 2 * cC r * cW * X.τ * ∑ u ∈ X.win, X.η * w (X.η * u) ≤ 2 * cC r * cW * X.τ * 5 := by gcongr
    _ = (10 * 1) * (cC r * 1 * (cW * 1)) * X.τ := by ring
    _ ≤ (10 * r ^ 2) * (200 * cC r * √cW * (cW * cH r)) * X.τ := by
        gcongr
        · nlinarith
        · linarith
    _ = _ := by unfold c5 cS; ring

end World
end Packets
