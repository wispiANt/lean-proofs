module

public import RangeSumDegreeGap.RangeGap
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

open Polynomial
namespace RangeGap
variable {p : ℕ} [hp : Fact p.Prime]

private lemma endpoint_euler (h : (ZMod p)[X]) (s : ZMod p)
    (hdeg : 2 * h.natDegree + 1 = p) (hpos : 0 < h.natDegree)
    (he : X * derivative h + X * derivative h + h = C s) :
    h = C (h.coeff 0) + C h.leadingCoeff * X ^ h.natDegree := by
  ext n
  rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
  split_ifs with h0 hd hd
  · omega
  · simp [h0]
  · simp [hd]
  rw [zero_add]
  by_cases hn : h.natDegree < n
  · exact coeff_eq_zero_of_natDegree_lt hn
  cases n with
  | zero => contradiction
  | succ j =>
    have hn' : ((↑(2 * (j+1) + 1 : ℕ)) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff (j+1)) he
    simp only [coeff_add, coeff_X_mul, coeff_derivative, coeff_C, ite_eq_right h0] at hc
    apply (mul_eq_zero.mp (show h.coeff (j+1) * (↑(2 * (j+1) + 1 : ℕ) : ZMod p) = 0 from ?_)).resolve_right hn'
    push_cast
    linear_combination hc

private lemma endpoint_shift (h : (ZMod p)[X]) (b s : ZMod p)
    (hdeg : 2 * h.natDegree + 1 = p) (hpos : 0 < h.natDegree)
    (he : (X - C b) * derivative h + (X - C b) * derivative h + h = C s) :
    ∃ c : ZMod p, c ≠ 0 ∧ h = C (h.eval b) + C c * (X - C b)^h.natDegree := by
  let g := h.comp (X + C b)
  have hg : g.natDegree = h.natDegree := by
    unfold g
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hdiff : derivative g = (derivative h).comp (X + C b) := by
    unfold g
    rw [derivative_comp, map_add, derivative_X, derivative_C, add_zero, one_mul]
  have he' : X * derivative g + X * derivative g + g = C s := by
    rw [hdiff]
    have hh := congrArg (fun f : (ZMod p)[X] => f.comp (X + C b)) he
    simpa only [add_comp, mul_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] using hh
  refine ⟨g.leadingCoeff, leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)), ?_⟩
  have hg0 : g.coeff 0 = h.eval b := by
    unfold g
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have hh := endpoint_euler g s (by omega) (by omega) he'
  rw [hg0, hg] at hh
  have hc := congrArg (fun f : (ZMod p)[X] => f.comp (X - C b)) hh
  simpa only [g, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
    mul_comp, pow_comp] using hc

private lemma endpoint_linear (A R : (ZMod p)[X])
    (ha : derivative A = 2 * R) (hda : A.natDegree = 1) :
    ∃ b : ZMod p, A = 2 * R * (X - C b) := by
  have h₁ : A.coeff 1 ≠ 0 := by
    rw [← hda, coeff_natDegree, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hl := eq_X_add_C_of_natDegree_le_one hda.le
  rw [hl, map_add, derivative_mul, derivative_C, derivative_C, derivative_X,
    zero_mul, mul_one, zero_add, add_zero] at ha
  refine ⟨-(A.coeff 0 / A.coeff 1), ?_⟩
  rw [← ha, mul_sub, ← map_mul, mul_neg, mul_div_cancel₀ _ h₁, map_neg, sub_neg_eq_add]
  exact hl

private lemma endpoint_value (h : (ZMod p)[X]) (b : ZMod p)
    (hz : (rootProduct h).eval b = 0) : h.eval b ≠ 0 := by
  intro he
  unfold rootProduct at hz
  rw [eval_prod] at hz
  apply (Finset.prod_ne_zero_iff.mpr ?_) hz
  intro a _
  by_cases ha : b = a
  · simp [← ha, he]
  · simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr ha)

theorem endpoint_shape (h : (ZMod p)[X]) (hodd : Odd p) (h5 : 5 ≤ p)
    (hdeg : h.natDegree = (p-1)/2) (hsum : ∑ a : ZMod p, (h.eval a).val = p) :
    ∃ a c b : ZMod p, a ≠ 0 ∧ c ≠ 0 ∧ h = C a + C c * (X - C b)^((p-1)/2) := by
  have hpos : 0 < h.natDegree := by omega
  obtain ⟨m, hm⟩ := hodd
  have hlt' : h.natDegree < p := by omega
  let F := rootProduct h
  let W := (X ^ p - X : (ZMod p)[X])
  let u := F - W
  let R := derivative F + h
  have hf : F.natDegree = p := prod_natDegree h hsum
  have hf0 : F ≠ 0 := (prod_monic h).ne_zero
  have he : W * derivative F = -(F * h) := prod_derivative h hlt'
  obtain ⟨hdf, hs⟩ := degree_shift h hpos hlt' hsum
  change (derivative F).natDegree = h.natDegree at hdf
  change (F - X ^ p).natDegree = h.natDegree + 1 at hs
  have hdf0 : derivative F ≠ 0 := ne_zero_of_natDegree_gt (hdf.symm ▸ hpos : 0 < (derivative F).natDegree)
  have hu : u.natDegree = h.natDegree + 1 := by
    have hx : (X : (ZMod p)[X]).natDegree < (F - X ^ p).natDegree := by
      rw [natDegree_X, hs]
      omega
    change (F - (X ^ p - X)).natDegree = _
    rw [← sub_add, natDegree_add_eq_left_of_natDegree_lt hx, hs]
  have hu0 : u ≠ 0 := ne_zero_of_natDegree_gt (show 0 < u.natDegree by omega)
  have hder : derivative u = derivative F + 1 := by
    unfold u W
    rw [map_sub, derivative_W, sub_neg_eq_add]
  have heq : u * derivative F = R * F := by
    unfold u R
    rw [sub_mul, he]
    ring
  have hr : R ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at heq
    exact mul_ne_zero hu0 hdf0 heq
  have hdegR := congrArg natDegree heq
  rw [natDegree_mul hu0 hdf0, natDegree_mul hr hf0, hf, hdf, hu] at hdegR
  have hdr : R.natDegree = 0 := by omega
  have heq' : u * derivative u = (1+R)*u + R*(X^p-X) := by
    rw [hder, mul_add, heq]
    change R * F + u * 1 = (1+R)*u + R*W
    unfold u
    ring
  obtain ⟨A, B, hsq, ha, hb, hda, hdb⟩ :=
    truncate_square u R 0 heq' hdr (by omega) (by omega)
  let D := A * derivative u - R * u
  have hdd : D.natDegree ≤ 1 := by
    have hD : u * (D - A) = R * (A * u - B) := by
      dsimp [D]
      linear_combination A * heq' - R * hsq
    by_cases h : D = 0
    · simp [h]
    have hprod : u * D = A * u + R * (A * u - B) := by
      linear_combination hD
    have hd := natDegree_mul hu0 h
    rw [hprod] at hd
    have hau := natDegree_mul_le (p := A) (q := u)
    have hsub := natDegree_sub_le (A * u) B
    have hmul := natDegree_mul_le (p := R) (q := A * u - B)
    have hadd := natDegree_add_le (A * u) (R * (A * u - B))
    omega
  have hrC := eq_C_of_natDegree_eq_zero hdr
  obtain ⟨k, hk⟩ : ∃ k : ZMod p, D = A * C k := by
    by_cases h1 : D = A
    · exact ⟨1, by rw [map_one, mul_one, h1]⟩
    by_cases h2 : D = A * R
    · exact ⟨R.coeff 0, by rw [← hrC, h2]⟩
    have := gap_bound F u R A D 0 hr heq hder rfl h1 h2 hdr hda hdd
    omega
  obtain ⟨b, hab⟩ := endpoint_linear A R ha hda
  let Y := (X - C b : (ZMod p)[X])
  have hODE : 2 * Y * derivative u - u = 2 * Y * C k := by
    apply mul_left_cancel₀ hr
    unfold D at hk
    rw [hab] at hk
    unfold Y
    linear_combination hk
  have hv : h.eval b ≠ 0 := by
    apply endpoint_value
    have hz := congrArg (fun f : (ZMod p)[X] => f.eval b) hODE
    simpa [Y, u, F, W, ZMod.pow_card] using hz
  have hu' : derivative u = C (R.coeff 0) + 1 - h := by
    rw [← hrC, hder]
    unfold R
    ring
  rw [hu'] at hODE
  have hdiff := congrArg (derivative (R := ZMod p)) hODE
  have hY : derivative Y = 1 := by simp [Y]
  rw [map_sub, derivative_mul, derivative_mul, hY, derivative_ofNat, map_sub,
    map_add, derivative_C, derivative_one, hu', derivative_mul, derivative_mul, hY, derivative_ofNat, derivative_C] at hdiff
  have heuler : Y * derivative h + Y * derivative h + h = C (R.coeff 0 + 1 - 2 * k) := by
    rw [map_sub, map_add, map_mul, map_one, map_ofNat C]
    linear_combination -hdiff
  obtain ⟨c,hc,hshape⟩ := endpoint_shift h b _ (by omega) hpos heuler
  exact ⟨_, c, b, hv, hc, hdeg ▸ hshape⟩

end RangeGap
