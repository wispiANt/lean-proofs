module
public import TruncatedKatona.EntropyFlow
public import TruncatedKatona.Exchange
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open Finset Real Filter Topology Exchange
noncomputable section
namespace CubeEntropy
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma mass_pos {a : Finset α → ℝ} (ha : ∀ z, 0 < a z) (z : Finset α) :
    0 < mass a (1/2) z :=
  mul_pos (flow_pos ha (by norm_num) z) (flow_pos ha (by norm_num) zᶜ)

lemma mass_dom {a : Finset α → ℝ} (ha : ∀ z, 0 < a z) (z : Finset α) :
    mass a (1/2) z ≤ ∑ x ∈ z.powerset, mass a 0 x := by
  simp only [mass, back, rev, sub_zero, flow_zero]
  conv_lhs => lhs; unfold flow
  rw [sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul (mul_le_of_le_one_right (ha x).le
    (pow_le_one₀ (by norm_num) (by norm_num))) ?_ (flow_pos ha (by norm_num) _).le (ha x).le
  simp only [flow, one_pow, mul_one]
  refine le_trans (b := ∑ y ∈ (zᶜ).powerset, a y) ?_ ?_
  · exact sum_le_sum fun y _ => mul_le_of_le_one_right (ha y).le
      (pow_le_one₀ (by norm_num) (by norm_num))
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => (ha y).le)
  exact powerset_mono.mpr (Finset.compl_subset_compl.mpr (mem_powerset.mp hx))

variable {R : Finset (Finset α)} {a : ℕ → Finset α → ℝ}
variable (ha : ∀ i z, 0 < a i z)
variable (hl : ∀ z, Tendsto (fun i => mass (a i) 0 z) atTop (𝓝 (if z ∈ R then 1 else 0)))

include ha hl in
lemma mass_out {z : Finset α} (hz : z ∉ intervals R) :
    Tendsto (fun i => mass (a i) (1/2) z) atTop (𝓝 0) := by
  have hzero (w : Finset α) (hw : ∀ x ∈ w.powerset, x ∉ R) :
      Tendsto (fun i => mass (a i) (1/2) w) atTop (𝓝 0) := by
    have h : Tendsto (fun i => ∑ x ∈ w.powerset, mass (a i) 0 x) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum w.powerset (f := fun x i => mass (a i) 0 x)
        (a := fun _ => 0) (fun x hx => by simpa [hw x hx] using hl x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (mass_pos (ha i) w).le) (fun i => mass_dom (ha i) w)
  by_cases hx : ∃ x ∈ R, x ⊆ z
  · obtain ⟨x,hx,hxz⟩ := hx
    have h := hzero zᶜ (fun y hy hyR => hz (mem_intervals.mpr
      ⟨x,hx,y,hyR,hxz,Finset.subset_compl_comm.mp (mem_powerset.mp hy)⟩))
    simpa only [mass, back, rev, compl_compl, show (1:ℝ)-1/2 = 1/2 by norm_num, mul_comm] using h
  exact hzero z (fun x hx' hxR => hx ⟨x,hxR,mem_powerset.mp hx'⟩)

include hl in
lemma total_limit : Tendsto (fun i => total (a i)) atTop (𝓝 (R.card : ℝ)) := by
  simpa [total, ← sum_filter] using tendsto_finsetSum univ (fun z _ => hl z)

include hl in
lemma delta_limit : Tendsto (fun i => delta (a i)) atTop
    (𝓝 (∑ z ∈ R, ((Fintype.card α : ℝ) - 2*z.card))) := by
  simpa [delta, mul_ite, ← sum_filter] using tendsto_finsetSum univ
    (fun z _ => (hl z).const_mul ((Fintype.card α : ℝ) - 2*z.card))

include hl in
lemma endpoint_limit : Tendsto (fun i => ∑ z, mass (a i) 0 z * log (mass (a i) 0 z))
    atTop (𝓝 0) := by
  simpa [apply_ite Real.log, Function.comp_def] using tendsto_finsetSum univ
    (fun z _ => Real.continuous_mul_log.continuousAt.tendsto.comp (hl z))

lemma tangent {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (1 + log r) * x + -r ≤ x * log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hx)
  rw [Real.log_div hr.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at h'
  linarith

def rest (R : Finset (Finset α)) (r : ℝ) (a : Finset α → ℝ) (z : Finset α) :=
  if z ∈ intervals R then -r else mass a (1/2) z * log (mass a (1/2) z) - (1+log r)*mass a (1/2) z

lemma lower {b : Finset α → ℝ} (hb : ∀ z, 0 < b z) (R : Finset (Finset α)) {r : ℝ}
    (hr : 0 < r) : (1 + log r) * total b + ∑ z, rest R r b z ≤
      ∑ z, mass b 0 z * log (mass b 0 z) - gap b := by
  apply le_trans _ (midpoint hb)
  rw [total, ← mass_const b (1/2), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  unfold rest
  split
  · exact tangent hr (mass_pos hb z)
  · exact le_of_eq (by ring)

include ha hl in
lemma rest_limit (r : ℝ) :
    Tendsto (fun i => ∑ z, rest R r (a i) z) atTop (𝓝 ((intervals R).card * -r)) := by
  have h (z : Finset α) : Tendsto (fun i => rest R r (a i) z) atTop
      (𝓝 (if z ∈ intervals R then -r else 0)) := by
    by_cases hz : z ∈ intervals R
    · simp [rest, hz]
    have hm := mass_out ha hl hz
    simpa [rest, hz, Function.comp_def] using
      (Real.continuous_mul_log.continuousAt.tendsto.comp hm).sub (hm.const_mul (1 + log r))
  simpa [← sum_filter] using tendsto_finsetSum univ (fun z _ => h z)

lemma conclude {m b n d : ℝ} (hm : 0 < m) (hb : 0 < b)
    (h : (1 + log (m/b))*m + b * -(m/b) ≤ 0 - d^2/(2*n*m)) :
    log m + d^2/(2*n*m^2) ≤ log b := by
  rw [Real.log_div hm.ne' hb.ne', mul_neg, mul_div_cancel₀ _ hb.ne'] at h
  apply le_of_mul_le_mul_right _ hm
  rw [add_mul, show d^2/(2*n*m^2)*m = d^2/(2*n*m) by
    rw [pow_two m, ← mul_assoc, ← div_div, div_mul_cancel₀ _ hm.ne']]
  linarith

theorem intervals_entropy (hr : R.Nonempty) (hn : 0 < Fintype.card α)
    (hb : (intervals R).Nonempty) {a : ℕ → Finset α → ℝ} (ha : ∀ i z, 0 < a i z)
    (hl : ∀ z, Tendsto (fun i => mass (a i) 0 z) atTop (𝓝 (if z ∈ R then 1 else 0))) :
    log R.card + (∑ z ∈ R, ((Fintype.card α : ℝ) - 2*z.card))^2 /
      (2*Fintype.card α*(R.card:ℝ)^2) ≤ log (intervals R).card := by
  have hm : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hr
  have hB : 0 < ((intervals R).card : ℝ) := by exact_mod_cast card_pos.mpr hb
  let r := (R.card : ℝ)/(intervals R).card
  have hg := ((delta_limit hl).pow 2).div ((total_limit hl).const_mul (2*(Fintype.card α : ℝ)))
    (by positivity)
  apply conclude hm hB
  exact le_of_tendsto_of_tendsto
    (((total_limit hl).const_mul (1+log r)).add (rest_limit ha hl r))
    ((endpoint_limit hl).sub hg)
    (Eventually.of_forall (fun i => lower (ha i) R (div_pos hm hB)))

end CubeEntropy
