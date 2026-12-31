module
public import AsymmetricCovering.SupportTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit numerical hypotheses for the matching lemma at every
fixed tolerance and all sufficiently large t. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Filter Real Topology
noncomputable section

theorem choose_root {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 1 ≤ x) :
    ∃ a : ℝ, 0 < a ∧ a^R = x := by
  have hc : Continuous (fun z : ℝ => z^R) := continuous_id.pow R
  have h : x ∈ Set.Icc ((1:ℝ)^R) (x^R) := ⟨by simpa using hx,le_self_pow₀ hx hr.ne'⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hx hc.continuousOn h
  exact ⟨a,lt_of_lt_of_le zero_lt_one ha.1,he⟩

theorem round_blocks (R : ℕ) {a A : ℝ} (ha : 0 < a) (hab : a < A) :
    ∀ᶠ t : ℕ in atTop, ∃ M : ℕ, 0 < M ∧
      a * ((t:ℝ)^R * t) + R ≤ (M:ℝ) ∧ (M:ℝ) ≤ A * ((t:ℝ)^R*t) := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hab)
  filter_upwards [hc.eventually (eventually_ge_atTop ((R:ℝ)+1)),eventually_ge_atTop 1] with t ht hp
  have hp' : 1 ≤ (t:ℝ) := by exact_mod_cast hp
  have ht' : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one hp'
  let x := a * ((t:ℝ)^R * t) + R
  have hx : 0 < x := by unfold x; positivity
  refine ⟨⌈x⌉₊,Nat.ceil_pos.mpr hx,Nat.le_ceil _,?_⟩
  have he : (t:ℝ) ≤ (t:ℝ)^R*t :=
    le_mul_of_one_le_left ht'.le (one_le_pow₀ hp')
  have hh := ht.trans (mul_le_mul_of_nonneg_left he (sub_pos.mpr hab).le)
  apply (Nat.ceil_lt_add_one hx.le).le.trans
  unfold x
  linarith

theorem ratio_bound {M R t : ℕ} {a A ε : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hl : (R.factorial:ℝ) ≤ a^R) (hh : A^R ≤ (R.factorial:ℝ) + ε)
    (hm : a * ((t:ℝ)^R * t) + R ≤ (M:ℝ)) (hM : (M:ℝ) ≤ A * ((t:ℝ)^R*t)) :
    |(M:ℝ)^R / ((((t^R)^R:ℕ):ℝ) * ((t^R:ℕ):ℝ)) - R.factorial| ≤ ε := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hp : (0:ℝ) < (t:ℝ)^R*t := by positivity
  have h : a * ((t:ℝ)^R*t) ≤ (M:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
  push_cast
  rw [← mul_pow,← div_pow]
  have h1 : (R.factorial:ℝ) ≤ ((M:ℝ)/((t:ℝ)^R*t))^R :=
    hl.trans (pow_le_pow_left₀ ha.le ((le_div_iff₀ hp).mpr h) R)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have h2 := (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr hM) R).trans hh
  linarith

theorem numeric_labels {R : ℕ} (hr : 2 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (M : ℕ) (u b : ℝ), 0 < M ∧ 0 < u ∧ u ≤ 1 ∧
      ((t^R:ℕ):ℝ) + b ≤ meanBound M R ((t^R)^R) ∧
      (((t^R)^R:ℕ):ℝ) * Real.exp (M*u^2-u*b) < 1 ∧
      |(M:ℝ)^R / ((((t^R)^R:ℕ):ℝ) * ((t^R:ℕ):ℝ)) - R.factorial| ≤ ε := by
  have hr' : 0 < R := by omega
  have hf : (1:ℝ) ≤ R.factorial := by exact_mod_cast (R.factorial_pos : 1 ≤ R.factorial)
  obtain ⟨a,ha,ha'⟩ := choose_root hr' (show (1:ℝ) ≤ R.factorial + ε/2 by linarith)
  obtain ⟨A,hA,hA'⟩ := choose_root hr' (show (1:ℝ) ≤ R.factorial + ε by linarith)
  have hab : a < A := lt_of_pow_lt_pow_left₀ R hA.le (by linarith)
  have hg : (1:ℝ) < a^R / R.factorial := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨p,hp,hp'⟩ := exists_between hg
  let δ := p - 1
  have hδ : 0 < δ := sub_pos.mpr hp
  let d := δ / (2*A)
  have hd : 0 < d := by unfold d; positivity
  have he : δ = 2*A*d := by unfold d; field_simp
  have hmean := slack_mean (A := A) (show 1+δ < a^R / R.factorial by unfold δ; linarith)
  have htail := below_exp (R*R) (show 0 < A*d^2 by positivity)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop d)
  filter_upwards [eventually_ge_atTop 1,round_blocks R ha hab,hmean,htail,hlarge]
    with t ht hround h1 h2 h3
  obtain ⟨M,hpM,hm,hM⟩ := hround
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  exact ⟨M,d/t,δ * (t:ℝ)^R,hpM,div_pos hd ht0,(div_le_one ht0).mpr h3,
    scale_mean hr' ht ha hA hδ hm hM h1,scale_tail hr ht' hA hd he hM h2,
    ratio_bound ha ht (by linarith) hA'.le hm hM⟩

end
end AsymmetricCovering.Liu
