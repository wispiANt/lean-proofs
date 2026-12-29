module
public import Critical.Barrier
public import Critical.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real
namespace Critical
namespace Gap
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {u w v x k : ℝ}

theorem sign_anti (u w : ℝ) (hv : v ∈ I) (hk : 0 < k) :
    StrictAntiOn (signTerm u w v k) I := by
  intro a ha b hb lt
  have A := scale_pos hk ha
  have B := scale_pos hk hb
  have h := E_mono hv (show (scale k b)⁻¹ ∈ Ioi 0 from inv_pos.mpr B)
    (show (scale k a)⁻¹ ∈ Ioi 0 from inv_pos.mpr A)
    ((inv_lt_inv₀ B A).mpr (scale_mono hk ha hb lt))
  exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left h (by positivity : 0 < 1+1/k)) _) (rpow_pos_of_pos hk v)) _

theorem diff_eq (hu : u ∈ Ioo (0 : ℝ) n) (v k : ℝ) (hx : x ∈ I) :
    diff u (n-u) v k x = kernel u (n-u) x * (H v (scale k x) - B n x u v) := by
  rw [diff,B_K (Ioo_subset_Icc_self hu) v hx,K,kernel_split hx]
  have A := kernel_pos hx u (n-u)
  have D := kernel_pos hx v (1-v)
  field_simp
  ring

theorem B_lt (hu : u ∈ Ioo (0 : ℝ) n) (hv : v ∈ I) (hk : 0 < k)
    (kw : (u+1)*k = n-u) (hx : x ∈ I) :
    B n x u v < H v (scale k x) := by
  have hw := sub_pos.mpr hu.2
  have e₀ : diff u (n-u) v k 0 = 0 := by
    rw [diff,kernel_zero hu.1,Z_zero hu.1.le hw.le hv,zero_mul,add_zero]
  have e₁ : diff u (n-u) v k 1 = 0 := by
    rw [diff,kernel_one _ hw,Z_one hu.1.le hw.le hv,zero_mul,add_zero]
  have d := fun z (hz : z ∈ I) => diff_deriv hu.1 hw hv hk kw hz
  have hc : ContinuousOn (diff u (n-u) v k) J := by
    apply bounded_boundary hu.1 hw e₀ e₁ _ (fun z hz => (d z hz).continuousAt)
    intro z hz
    rw [diff_eq hu v k hz,abs_mul,abs_of_pos (kernel_pos hz _ _)]
    have A := H_mem hv (scale_pos hk hz)
    have D := B_mem (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) hz
    exact mul_le_of_le_one_right (kernel_pos hz _ _).le (abs_le.mpr
      ⟨by linarith [A.1,D.2],by linarith [A.2,D.1]⟩)
  have P (z) (hz : z ∈ I) : 0 < kernel (u+v) (n-u+1-v) z / (z*(1-z)) :=
    div_pos (kernel_pos hz _ _) (mul_pos hz.1 (sub_pos.mpr hz.2))
  have g := hump hc d e₀ e₁ (fun a ha b hb l e =>
    mul_neg_of_pos_of_neg (P b hb) ((sign_anti _ _ hv hk ha hb l).trans_le
      (nonpos_of_mul_nonpos_right e (P a ha)))) x hx
  rw [diff_eq hu v k hx] at g
  exact sub_pos.mp (pos_of_mul_pos_right g (kernel_pos hx _ _).le)

theorem H_exp (v L : ℝ) : H v (exp L) = chord L v := by
  by_cases e : L = 0
  · simp [H,chord,e]
  have h : exp L ≠ 1 := fun h => e (exp_injective (h.trans exp_zero.symm))
  rw [H_eq v (exp_pos L) h,rpow_def_of_pos (exp_pos L),log_exp,chord,ite_eq_right e]

theorem gap_bound (n : ℕ) (hx : x ∈ I) : GapBound n x := by
  intro u hu v hv
  have a := hu.1
  have b := sub_pos.mpr hu.2
  have c := sub_pos.mpr hx.2
  have p : 0 < u+1 := by positivity
  have m : 0 < (n : ℝ)+1 := by positivity
  have hb : (u+1)/((n : ℝ)+1) ∈ I :=
    ⟨div_pos p m,(div_lt_one m).mpr (by linarith [hu.2])⟩
  have e : exp (slope n x u) = scale ((n-u)/(u+1)) x := by
    rw [slope,exp_sub,exp_logOdds hx,exp_logOdds hb,scale]
    have h := sub_pos.mpr hb.2
    field_simp
    ring
  rw [← H_exp,e]
  exact B_lt hu hv (div_pos b p) (mul_div_cancel₀ _ p.ne') hx

end Gap

/-- Lemma 4. Direct cutoff comparison, with the continuous value at L = 0. -/
theorem random_gap : RandomGap := by
  intro n q hq
  refine ⟨?_,fun v hv => Gap.B_strict n hq hv,Gap.gap_bound n hq⟩
  intro v hv
  rcases hv.1.eq_or_lt with e|h
  · subst v
    intro a ha b hb _
    simp [B]
  rcases hv.2.eq_or_lt with e|k
  · subst v
    intro a ha b hb _
    simp [B,div_self (sub_pos.mpr (F_step hq ha)).ne',div_self (sub_pos.mpr (F_step hq hb)).ne']
  exact (Gap.B_strict n hq ⟨h,k⟩).monotoneOn

/-- Theorem 3, with the iff classification for the original omission rows. -/
theorem rank_bound : RankBound := rank_of_gap random_gap

/-- Lemma 5. Empty present sections have rank -1. -/
theorem last_coordinate {n : ℕ} {q : ℝ} {U : EF.Family (n+1)}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hf : EF.Right U)
    (hd : EF.Downward U) (hne : U.Nonempty) :
    dropRank q U ∈ Icc (0 : ℝ) 1 ∧
      (dropRank q U = 1 → ∃ j : ℕ, j ≤ n ∧ U = EF.ball Finset.univ j) := by
  apply unit_rank hq hf hd hne
  intro j hj v hv
  exact Gap.B_strict n hq hv ⟨Nat.cast_nonneg j,by exact_mod_cast hj.le⟩
    ⟨by positivity,by exact_mod_cast hj⟩ (by linarith)

/-- Lemma 6 with m = n+1. -/
theorem pooling {n : ℕ} {q a h : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ)) (hh : h ∈ Ioc (0 : ℝ) 1) :
    let u := pool n q a h
    u-a < pooled ((u+1)/((n : ℝ)+1)) q h :=
  pool_lt (Gap.gap_bound n hq) hq ha hh

end Critical
