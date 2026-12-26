module
public import CrossMany.Strict
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r n t k : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h
local notation "K" => (H r ε:ℝ)
local notation "T" => scale p G a
local notation "Y" => suffix (n+1) k
local notation "D" => heights p θ ε a G k
local notation "β" => rates p s
local notation "U" => fun i => Atom.plus Y (β i) (-log s) (D i)
local notation "V" => fun i => Atom.minus Y (β i) (-log s) (D i)

theorem scale_small : T ≤ 1/(100*K^43) := by
  have k0 := h.pos
  apply h.scale_upper.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [h.huge (by decide : 57 ≤ 99),pow_pos k0 57]

theorem strict_gap : 24*T+20*(1/K^10) < 1/K^2 := by
  have k0 := h.pos
  have v : T ≤ 1/(100*K^2) :=
    h.scale_small.trans (one_div_le_one_div_of_le (by positivity)
      (by linarith [h.pow (by decide : 2 ≤ 43)]))
  have w : 1/K^10 ≤ 1/(100*K^2) := one_div_le_one_div_of_le (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right h.big (sq_nonneg K),h.pow (by decide : 3 ≤ 10),
      sq_nonneg K])
  linarith [show 1/K^2 = 100*(1/(100*K^2)) by ring,one_div_pos.mpr (sq_pos_of_pos k0)]

theorem width_ok (i : Fin r) (small : (U) i+(V) i ≤ 12*T) :
    Heights.deviation Y (β i) (-log s) (D i) ≤ Heights.width (β i) K := by
  have k0 := h.pos
  by_cases hi : ActiveRow (H r ε) (n+1) (a i)
  · rw [Atom.plus_add]
    apply small.trans
    obtain ⟨b,c⟩ := h.beta_range i hi
    have g : 1/(2*K^40) ≤ min (β i) (1-β i) :=
      le_min b ((one_div_le_one_div_of_le (by positivity)
        (by linarith [h.pow (by decide : 1 ≤ 40)] : 2*K ≤ 2*K^40)).trans c)
    apply le_trans _ (div_le_div_of_nonneg_right g (pow_pos k0 3).le)
    apply (mul_le_mul_of_nonneg_left h.scale_small (by norm_num : (0:ℝ) ≤ 12)).trans
    field_simp
    norm_num
  have eq : D i = fun _ => 0 := by funext X; simp [heights,hi]
  rw [eq,Heights.deviation]
  simp only [Int.cast_zero,mul_zero,exp_zero,sub_self,abs_zero,Heights.avg_const]
  exact div_nonneg (le_min (h.beta_pos i).le (sub_nonneg.mpr (h.beta_lt i).le)) (by positivity)

theorem contradiction (hk : k < H r ε^18) (good : ∑ i, leakage p θ ε a G k i ≤ T/K^10) : False := by
  have ep := h.scale_pos
  have k0 := h.pos
  have es : T ≤ 1/100 := h.scale_small.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_pow₀ h.one (n := 43)]))
  have el : 1/K^10 ≤ 1/100 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [h.big,h.pow (by decide : 1 ≤ 10)])
  have gl := h.gain_estimate hk good
  have ll := h.loss_estimate hk good
  have u (i) : 0 ≤ (U) i := Atom.plus_nn (h.beta_pos i).le (h.beta_lt i).le
  have v (i) : 0 ≤ (V) i := Atom.minus_nn (h.beta_pos i).le (h.beta_lt i).le
  have us := sum_nonneg (s := univ) fun i _ => u i
  have vs := sum_nonneg (s := univ) fun i _ => v i
  have prod := h.moment_prod h.param
  have bs : ∀ i, 0 < β i := h.beta_pos
  have bt : ∀ i, β i < 1 := h.beta_lt
  have weak := Heights.combined bs bt h.big h.log_gap prod (h.height hk.le) (h.feasible hk.le)
  have wl : ∑ i, log (1+(U) i-(V) i) ≤ 0 := by
    simp_rw [Atom.plus_minus] at weak
    exact le_of_add_le_of_nonneg_left weak
      (div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (sq_nonneg _))
  have los : losses p G a ≤ T := le_add_of_nonneg_left (sum_nonneg fun i _ => h.gain_nn i)
  have vb : ∑ i, (V) i ≤ 2*T := by
    rw [div_eq_mul_one_div T] at ll
    nlinarith only [el,ep,ll,los,vs]
  have bound := Closing.row_bound u v ep es vb wl
  have small (i) := h.width_ok (k := k) i (bound i)
  have strict := Heights.strict bs bt h.big h.log_gap prod (h.height hk.le) (h.feasible hk.le) small
  simp_rw [Atom.plus_minus,Atom.plus_add] at strict
  have q := Closing.strict_sum u v ep es bound strict
  rw [div_eq_mul_one_div T] at ll gl
  exact Closing.impossible ep rfl h.losses_le us vs (by positivity) el gl ll q h.strict_gap
end Deep

theorem no_obstruction : NoObstruction := by
  intro r t n hr ht ε he p hp hd big G h
  have pos : 1 ≤ H r ε := by have := (H_large hr he).1; omega
  have l := (Nat.pow_le_pow_right pos (by decide : 20 ≤ 100)).trans big
  obtain ⟨θ,a,u⟩ := big_obstruction hr he hp hd l h
  have m := big.trans (h.size.trans (Nat.le_succ _))
  obtain ⟨s,q⟩ := u.parameter ((Nat.pow_le_pow_right pos (by decide : 26 ≤ 100)).trans m)
  have d : Deep r ε p θ t n G a s := ⟨u,m,q⟩
  obtain ⟨k,hk,good⟩ := d.common
  exact d.contradiction hk good

/-- Theorem 1, with the polynomial cutoffs and all ties before shifting. -/
theorem theorem_one : TheoremOne := theorem_one_of_no_obstruction no_obstruction

/-- Uniform finite list of the original extremizers, including every embedding. -/
theorem formula : Formula := table_from_theorem_one theorem_one
end CrossMany
