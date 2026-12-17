module
public import FiskMinors.Preserve
public section
open Polynomial
namespace Fisk

theorem Cert.away {p q : P} (h : Cert p q) : Away p := by
  intro t ht e
  simpa [e] using h t ht

theorem prop_zero {f g : P} (w : ℕ → ℝ) (h : PropTo f g) : Dw w f g = 0 := by
  obtain ⟨c,rfl⟩ := h
  rw [Dw_C_mul, Dw_self, mul_zero]

theorem Diag.pair {w : ℕ → ℝ} (h : Diag (delta w)) (hw : w 0 = 1)
    {f g : P} (hf : f.IsNonposRealRooted) (hd : Deletions f g) (hn : ¬ PropTo f g) :
    (Dw w f g).natDegree + 1 = f.natDegree ∧
    (Dw w f g).IsNonposRealRooted ∧ Cert (Dw w f g) (U (delta w) f) ∧
    (0 < f.coeff 0 → Good (Dw w f g)) := by
  have hu : delta w 0 = 1 := hw
  obtain ⟨c,S,p,r,hs,eg⟩ := hd
  have hS : S.Nonempty := by
    by_contra! he
    exact hn ⟨c, by simpa [he] using eg⟩
  have he (i : ℝ) (hi : i ∈ S) := (hs i hi).1
  have hr (i : ℝ) (hi : i ∈ S) := (hs i hi).2
  have hp (i : ℝ) (hi : i ∈ S) := (del_props hf (he i hi)).2.1
  have deg (i : ℝ) (hi : i ∈ S) := (del_props hf (he i hi)).2.2
  have eq := Dw_decomposition w f g S Neg.neg r p c
    (fun i hi => by simpa [sub_eq_add_neg] using he i hi) eg
  have coef (k : ℕ) : (Dw w f g).coeff k =
      ∑ i ∈ S, r i * (U (delta w) (p i)).coeff k := by
    rw [eq, finsetSum_coeff]
    simp [coeff_C_mul]
  have cert : Cert (Dw w f g) (U (delta w) f) := by
    intro t ht
    rw [eq]
    change 0 < (t * ((eval₂RingHom Complex.ofRealHom (t^2)) _) / _).re
    rw [map_sum, Finset.mul_sum, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_pos (fun i hi => ?_) hS
    rw [map_mul]
    change 0 < (t * ((eval₂ Complex.ofRealHom (t^2) (C (r i))) * val (U (delta w) (p i)) (t^2)) / _).re
    rw [eval₂_C, Complex.ofRealHom_eq_coe,
        mul_left_comm t, mul_div_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (hr i hi) (h.delete hf (he i hi) t ht)
  let n := f.natDegree - 1
  have dn (i : ℝ) (hi : i ∈ S) : (p i).natDegree = n := by
    unfold n; rw [← deg i hi]; omega
  have top : 0 < (Dw w f g).coeff n := by
    rw [coef]
    refine Finset.sum_pos (fun i hi => mul_pos (hr i hi) ?_) hS
    rw [← dn i hi, coeff_U_top hu]
    exact sq_pos_of_pos (hp i hi).1.2
  have dn' : (Dw w f g).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ top.ne'
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coef]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (p := U _ _) (by rwa [natDegree_U hu, dn i hi]), mul_zero]
  have np := cert.away.nonpos (by rw [← coeff_natDegree, dn']; exact top)
  refine ⟨?_, np, cert, fun hz => good_of_nonpos np ?_⟩
  · obtain ⟨i,hi⟩ := hS
    rw [dn', ← dn i hi, deg i hi]
  · rw [coef]
    refine Finset.sum_pos (fun i hi => mul_pos (hr i hi) ?_) hS
    rw [coeff_U_zero hu]
    apply sq_pos_of_ne_zero
    intro e
    have hz' := hz
    rw [he i hi, coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero (p i), e, mul_zero] at hz'
    exact lt_irrefl _ hz'
end Fisk
