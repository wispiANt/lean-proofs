module
public import CrossMany.Leak
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC Real
open ThreeWise (degree count bin)
namespace CrossMany
variable {r n t k j : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3
local notation "N" => H r ε ^ 18
local notation "E₀" => leaks p θ ε a G
local notation "T" => scale p G a

theorem atom_le_S {m j : ℕ} {v : ℝ} (hv : 0 < v) :
    topAtom v m j ≤ S v m j :=
  single_le_sum (f := fun i => (m.choose i:ℝ)*v^i) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_self _))

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h
theorem odds_bound (i : Fin r) : w i ≤ 2*K^40 := by
  have k0 := h.pos
  have y := h.p_floor h.dim26 i
  rw [div_le_iff₀ (by positivity)] at y
  unfold oddsVec odds
  rw [div_le_iff₀ (h.valid i).1]
  linarith [(h.valid i).1]

theorem tail_shift (i : Fin r) (hi : ActiveRow (H r ε) (n+1) (a i)) (d : ℕ) :
    S (w i) (n+1) (a i+d) ≤ (3*K^80)^d*S (w i) (n+1) (a i) := by
  have hw : 0 < w i := odds_pos (h.valid i)
  have k0 := h.pos
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
    let j := a i+d
    have e : topAtom (w i) (n+1) (j+1) ≤ 2*K^80*topAtom (w i) (n+1) j := by
      have g : 0 ≤ topAtom (w i) (n+1) j := by unfold topAtom ThreeWise.bin; positivity
      by_cases u : j ≤ n+1
      · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (j+1:ℕ))
        rw [Suffix.atom_step u]
        have f : M ≤ (j+1:ℕ)*K^40 := by
          unfold ActiveRow at hi
          rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hi
          exact hi.le.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show a i ≤ j+1 by unfold j; omega)) (by positivity))
        have w1 := mul_le_mul (show M-j ≤ (j+1:ℕ)*K^40 by linarith [Nat.cast_nonneg (α := ℝ) j])
          (h.odds_bound i) hw.le (by positivity)
        linarith only [mul_le_mul_of_nonneg_left w1 g]
      have z : (n+1).choose (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      apply le_trans _ (mul_nonneg (by positivity : 0 ≤ 2*K^80) g)
      simp [topAtom,ThreeWise.bin,z]
    rw [S_succ]
    have v := e.trans (mul_le_mul_of_nonneg_left (atom_le_S hw) (by positivity))
    have y := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := 80)) (S_pos hw (n+1) j).le
    change S (w i) (n+1) j+topAtom (w i) (n+1) (j+1) ≤ 3*K^80*S (w i) (n+1) j
    linarith

theorem overhead :
    exp (-(K^5))*(3*K^80)^ℓ ≤ T/K^4 := by
  have k0 := h.pos
  have e := h.scale_pos
  have f := h.energy_lower h.dim26
  apply le_trans _ (div_le_div_of_nonneg_right f.le (pow_pos k0 4).le)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_mul (by norm_num) (by positivity),
    log_pow,log_div (by positivity) (by positivity),log_div (by norm_num) (by positivity),
    log_one,log_pow,log_pow]
  push_cast
  have v := log_le_sub_one_of_pos k0
  have u := mul_le_mul_of_nonneg_left v (pow_pos k0 3).le
  have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
    (pow_pos k0 3).le
  have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (pow_pos k0 3).le
  linarith only [v,u,g,q,h.pow (by decide : 1 ≤ 3),h.pow (by decide : 3 ≤ 4),
    mul_le_mul_of_nonneg_right h.big (pow_pos k0 4).le,pow_pos k0 3]
end Deep
end CrossMany
