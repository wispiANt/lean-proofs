module

public import Lee.Drift
public import Lee.Endpoints
public import Lee.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Finset Real

variable {α : Type} [DecidableEq α] {V : Finset α} {H P : Finset (Finset α)}
  {q d m : ℕ}

def live (V : Finset α) (P : Finset (Finset α)) := V \ P.biUnion id

lemma residual_sub (H P : Finset (Finset α)) : residual H P ⊆ H :=
  (filter_subset _ _).trans sdiff_subset

lemma live_linear (g : Regular V H (q+1) d) (P : Finset (Finset α)) :
    LinearOn (live V P) (residual H P) (q+1) where
  edges e he v hv := mem_sdiff.mpr ⟨g.edges e (residual_sub _ _ he) hv,fun h => by
    obtain ⟨f,hf,hv'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp ((mem_filter.mp he).2 f hf) hv' hv⟩
  uniform e he := g.uniform e (residual_sub _ _ he)
  linear e he f hf := g.linear e (residual_sub _ _ he) f (residual_sub _ _ hf)

lemma live_next (V : Finset α) (P : Finset (Finset α)) (e : Finset α) :
    live V (insert e P) = live V P \ e := by
  ext v; simp [live]; tauto

lemma residual_next (g : Regular V H (q+1) d) {e : Finset α} (he : e ∈ residual H P) :
    residual H (insert e P) = remove (residual H P) e := by
  have hne : e ≠ ∅ := by
    have h := g.uniform e (residual_sub _ _ he)
    rintro rfl; simp at h
  ext f
  by_cases hf : f = e
  · simp [hf,residual,remove,hne]
  simp [remove,residual,hf,and_assoc,and_comm,and_left_comm]

lemma live_cap (g : Regular V H (q+1) d) (P : Finset (Finset α)) :
    ∀ v ∈ live V P, (deg (residual H P) v : ℝ) ≤ d := by
  intro v hv
  have h := card_le_card (filter_subset_filter (v ∈ ·) (residual_sub H P))
  rw [g.degree v (mem_sdiff.mp hv).1] at h
  exact_mod_cast h

lemma energy_nonneg (V : Finset α) (H : Finset (Finset α)) (c : ℝ) :
    0 ≤ energy V H c := sum_nonneg fun _ _ => sq_nonneg _

lemma deviation_sq (V : Finset α) (H : Finset (Finset α)) (c : ℝ) :
    (∑ v ∈ V, |(deg H v : ℝ) - c|)^2 ≤ V.card * energy V H c := by
  simpa [energy] using sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ))
    (fun v => |(deg H v : ℝ)-c|)

noncomputable def cutoff (q : ℕ) := 2 * exp (drift q)
noncomputable def slack (q : ℕ) (D : ℝ) := density q * √(cutoff q) / √D
noncomputable def frac (q : ℕ) (N : ℝ) (i : ℕ) := 1 - ((q : ℝ)+1)*i/N
noncomputable def floorEdges (q : ℕ) (N D : ℝ) (i : ℕ) :=
  N * D / ((q : ℝ)+1) * frac q N i ^ (q+1) * (1 - slack q D)

lemma slack_pos (q : ℕ) {D : ℝ} (hd : 0 < D) : 0 < slack q D := by
  unfold slack cutoff density
  positivity

lemma deviation_bound {N D c : ℝ} (hn : 0 < N) (hd : 0 < D) (hv : (V.card : ℝ) ≤ N)
    (he : energy V H c ≤ cutoff q*N*D) :
    ∑ v ∈ V, |(deg H v : ℝ) - c| ≤ N*√(cutoff q)*√D := by
  have ht : 0 < cutoff q := by unfold cutoff; positivity
  have h := (deviation_sq V H c).trans (mul_le_mul hv he (energy_nonneg _ _ _) hn.le)
  have eq : (N*√(cutoff q)*√D)^2 = N*(cutoff q*N*D) := by
    rw [mul_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hd.le]; ring
  exact le_of_sq_le_sq (h.trans_eq eq.symm) (by positivity)

lemma edge_bounds {N D p : ℝ} (hn : 0 < N) (hd : 0 < D)
    (hp : 1/2 ≤ p) (hp' : p ≤ 1) (hs : slack q D ≤ 1/2)
    (g : LinearOn V H (q+1)) (hv : (V.card : ℝ) = N*p)
    (he : energy V H (D*p^q) ≤ cutoff q*N*D) :
    N*D/((q : ℝ)+1)*p^(q+1)*(1-slack q D) ≤ H.card ∧
    N*D ≤ 2*density q*H.card ∧ |offset V H (D*p^q)| ≤ N*D := by
  have hk : 1 ≤ (q : ℝ)+1 := by simp
  have hdens : 1 ≤ density q := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by norm_num))
  have h₁ := (abs_sum_le_sum_abs _ _).trans
    (deviation_bound hn hd (hv.le.trans (mul_le_of_le_one_right hn.le hp')) he)
  have h₂ : N*√(cutoff q)*√D = N*D*slack q D / density q := by
    unfold slack
    have := density_pos q
    field_simp
    rw [sq_sqrt hd.le]
  have h₃ := (le_div_iff₀ (density_pos q)).mp (h₁.trans_eq h₂)
  have h₄ := mul_le_mul_of_nonneg_left hs (mul_pos hn hd).le
  have h₅ := le_mul_of_one_le_right (abs_nonneg (offset V H (D*p^q))) hdens
  refine ⟨?_,?_,by unfold offset at *; linarith only [h₃,h₄,h₅,mul_pos hn hd]⟩
  all_goals
    have hb : 1 ≤ (2 : ℝ)^(q+1)*p^(q+1) := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    have h₆ := mul_le_mul_of_nonneg_right (neg_le_abs (∑ v ∈ V,
      ((deg H v : ℝ)-D*p^q))) (density_pos q).le
    have h₇ := h₆.trans h₃
    rw [sum_sub_distrib,degree_sum g,sum_const,nsmul_eq_mul,hv,Nat.cast_add,Nat.cast_one] at h₇
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ N*D*slack q D*((q : ℝ)+1) by have := slack_pos q hd; positivity)
    have hi := le_mul_of_one_le_right (show 0 ≤ N*D*slack q D by have := slack_pos q hd; positivity) hk
    apply le_of_mul_le_mul_right _ (density_pos q)
    unfold density at *
    rw [pow_succ p] at hh ⊢
    linarith only [hh,hi,h₇]
  · apply le_of_mul_le_mul_right _ (show 0 < (q : ℝ)+1 by positivity)
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ N*D*((q : ℝ)+1) by positivity)
    have hi := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (q : ℝ)+1)
    unfold density at *
    rw [pow_succ p] at hh
    linarith only [hh,h₇,hi,h₄, show 0 ≤ N*D*(q : ℝ) by positivity]

lemma drift_sum {N D p : ℝ} (hn : 0 < N) (hd : 0 < D) (hdn : D ≤ N)
    (hp : 1/2 ≤ p) (hp' : p ≤ 1) (hs : slack q D ≤ 1/2)
    (g : LinearOn V H (q+1)) (hv : (V.card : ℝ) = N*p)
    (cap : ∀ v ∈ V, (deg H v : ℝ) ≤ D)
    (he : energy V H (D*p^q) ≤ cutoff q*N*D) (hstep : ((q : ℝ)+1)/N ≤ p) :
    ∑ e ∈ H, (energy (V \ e) (remove H e) (D*(p-((q : ℝ)+1)/N)^q) + N*D) ≤
    H.card * ((1+drift q/N)*(energy V H (D*p^q)+N*D)) := by
  let b := D*p^q - D*(p-((q : ℝ)+1)/N)^q
  have hb : 0 ≤ b := sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hstep) (sub_le_self _ (by positivity)) _) hd.le)
  have hc : 0 ≤ D*p^q := by have : 0 ≤ p := by linarith
                            positivity
  have h := energy_sum g cap hc hb
  rw [show D*p^q-b = D*(p-((q : ℝ)+1)/N)^q by unfold b; ring] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add_left h _).trans ?_
  have hl := edge_bounds hn hd hp hp' hs g hv he
  have hv' := hv.le.trans (mul_le_of_le_one_right hn.le hp')
  have hce := center_error hn hd q hstep hp'
  refine scalar_drift q hn hd hdn hv' (energy_nonneg _ _ _) hl.2.1 ?_ hl.2.2 hb hce.1 ?_ ?_
  · refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2 |>.trans
      ((deviation_sq V H (D*p^q)).trans (mul_le_mul_of_nonneg_right hv' (energy_nonneg _ _ _)))).trans' ?_
    rw [sq_abs]; exact le_rfl
  · rw [hv]; exact hce.2
  · unfold offset
    rw [sum_sub_distrib,degree_sum g,sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Lee
