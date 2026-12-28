module

public import FixedProof.Locate.Location
public import FixedProof.Locate.PairEst
public import FixedProof.Locate.Regime
public import FixedProof.ModifiedRemoval

@[expose] public section

/-! The negative-score tail used to bound the loss from clipping in
Lemma 62(c). Theorem 56 supplies the weighted defect on the uniform slice. -/

open Finset LastTools LastClose

namespace Locate

theorem rejected_tail_le_defect {n d : ℕ} (F : Finset (Finset (Fin n)))
    (a : Fin n → ℝ) {z : ℝ} (hz : 0 < z) :
    E d (famB F a z) ≤ E d (famD F a) / min z 1 := by
  have m0 : 0 < min z 1 := lt_min hz zero_lt_one
  apply (le_div_iff₀ m0).2
  rw [mul_comm, ← E_mul]
  apply E_mono
  intro X _
  unfold famB evB
  split_ifs with h
  · have score : 0 ≤ Last.lin a X := hz.le.trans h.2
    unfold famD half
    rw [if_pos score, h.1, zero_sub, abs_neg, abs_one, abs_of_nonneg score, one_mul, mul_one]
    exact min_le_min h.2 le_rfl
  · rw [mul_zero]
    exact (famD_mem F a X).1

set_option maxHeartbeats 1500000 in
/-- A fixed negative-score tail has mass O(1/w), uniformly in the admissible
families at the reference width. This is the particle loss estimate before
the pointwise inclusion of removed sets in the negative tail. -/
theorem clipping_loss_bound {r : ℕ} (hr : 3 ≤ r) {ξ κ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hκ : 0 < κ) :
    ∃ C T : ℝ, 0 < C ∧ ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      |(x.m K : ℝ) - x.w| ≤ r → Last.Sized x.d F →
      Last.Feasible r x.t F → Last.Shifted F →
      (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      E x.d (famA F (dir x.d (Last.ind F)) κ) ≤ C / x.w := by
  let b := r - 1
  have hb : 2 ≤ b := by unfold b; omega
  have br : b + 1 = r := by unfold b; omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let z := κ / (2 * (b : ℝ))
  have z0 : 0 < z := by unfold z; positivity
  let M := min z 1
  have M0 : 0 < M := lt_min z0 zero_lt_one
  obtain ⟨Cp, ε, Cp0, ε0, pair⟩ := pair_est hb hκ
  obtain ⟨_, _, T₁, _, _, T₁big, tilts⟩ := location_tilts hr hξ0 hξ1 ε0
  obtain ⟨Cd, T₂, Cd0, defect, _⟩ := location_full hr hξ0 hξ1
  let T := max T₁ (max T₂ (2 / ε))
  refine ⟨Cp * (Cd / M) ^ 2, T, by positivity, ?_⟩
  intro x K F hT hlog hwidth hs hf hsh hcard
  obtain ⟨w64, dirOK, small, _, _⟩ := tilts x K F ((le_max_left _ _).trans hT) hlog hwidth hs hf hsh hcard
  have H := defect x K F ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
    hlog hwidth hs hf hsh hcard
  have tsmall : 2 / ε ≤ (x.t : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have tlarge : 8 * (r : ℝ) + 8 ≤ x.t := T₁big.trans ((le_max_left _ _).trans hT)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have t2 : (2 : ℝ) ≤ x.t := by linarith only [tlarge, r3]
  have t8 : (8 : ℝ) ≤ x.t := by linarith only [tlarge, r3]
  have t1 : (1 : ℝ) ≤ x.t := by linarith only [t2]
  have w4 : (x.t : ℝ) ^ 4 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w64
  have wt : (x.t : ℝ) ≤ x.w := (le_self_pow₀ t1 (by norm_num)).trans w4
  have wt2 : (x.t : ℝ) ^ 2 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w4
  have tr : (r : ℝ) ≤ x.t := by linarith only [tlarge, r3]
  have w8 : 8 * (x.t : ℝ) ≤ x.w := by
    have t3 : (x.t : ℝ) ^ 3 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w4
    have e : (8 : ℝ) ≤ (x.t : ℝ) ^ 2 := t8.trans (le_self_pow₀ t1 (by norm_num))
    calc
      _ ≤ (x.t : ℝ) ^ 2 * x.t := mul_le_mul_of_nonneg_right e (by positivity)
      _ = (x.t : ℝ) ^ 3 := by ring
      _ ≤ x.w := t3
  have w4r : 4 * (r : ℝ) ≤ x.w := by linarith only [tlarge, wt, r3]
  have hreg : ((x.t : ℝ) + r) ^ 3 ≤ x.w := by
    calc
      _ ≤ (2 * (x.t : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [tr]) 3
      _ = 8 * (x.t : ℝ) ^ 3 := by ring
      _ ≤ (x.t : ℝ) * (x.t : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right t8 (pow_nonneg (Nat.cast_nonneg x.t) 3)
      _ = (x.t : ℝ) ^ 4 := by ring
      _ ≤ x.w := w4
  have N : Num (b + 1) x.n x.d (x.t - 1) (x.u + (x.t - 1))
      (1 / (r : ℝ)) (dq x) (1 / √x.w) := by
    rw [br]
    exact (data_reg hr x w8 w4r hreg).num le_rfl
  have w0 := LastClose.data_w_pos x
  have t0 : (0 : ℝ) < x.t := by linarith only [t2]
  have dqsmall : dq x ≤ ε := by
    calc
      dq x ≤ ((x.t : ℝ) + r) / x.w := dq_le x
      _ ≤ 2 * (x.t : ℝ) / x.w := div_le_div_of_nonneg_right (by linarith only [tr]) w0.le
      _ ≤ 2 / (x.t : ℝ) := by
        rw [div_le_div_iff₀ w0 t0]
        nlinarith only [wt2]
      _ ≤ ε := by
        rw [div_le_iff₀ ε0] at tsmall
        exact (div_le_iff₀ t0).mpr (by linarith only [tsmall])
  let a := dir x.d (Last.ind F)
  have hf' : Last.Feasible (b + 1) x.t F := by simpa only [br] using hf
  have p := pair N F a _ hf' (by have := x.ht; omega) dirOK small dqsmall
  change E x.d (famA F a κ) ≤ Cp * E x.d (famB F a z) ^ 2 at p
  have pb := rejected_tail_le_defect (d := x.d) F a z0
  have pb0 : 0 ≤ E x.d (famB F a z) := E_nonneg fun X _ => (famB_mem F a z X).1
  have pB : E x.d (famB F a z) ≤ (Cd / M) / √x.w := by
    calc
      _ ≤ E x.d (famD F a) / M := pb
      _ ≤ (Cd / √x.w) / M := div_le_div_of_nonneg_right H.2.2.2 M0.le
      _ = (Cd / M) / √x.w := by ring
  calc
    _ ≤ Cp * E x.d (famB F a z) ^ 2 := p
    _ ≤ Cp * ((Cd / M) / √x.w) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pb0 pB 2) Cp0.le
    _ = Cp * (Cd / M) ^ 2 / x.w := by rw [div_pow, Real.sq_sqrt w0.le, mul_div_assoc]

end Locate
