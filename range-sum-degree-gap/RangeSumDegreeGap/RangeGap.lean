module

public import RangeSumDegreeGap.Moments
public import RangeSumDegreeGap.Truncation
public import RangeSumDegreeGap.Auxiliary
public import RangeSumDegreeGap.Divisibility

@[expose] public section

open Polynomial

namespace RangeGap

variable {p : ℕ} [hp : Fact p.Prime]

/-- The range sum uses integer representatives. The second inequality is
the denominator-free form of deg h ≥ 5(p-1)/9. -/
theorem range_sum_gap (h : (ZMod p)[X]) (hodd : Odd p)
    (hpos : 0 < h.natDegree) (hlt : h.natDegree ≤ p - 1)
    (hsum : ∑ a : ZMod p, (h.eval a).val = p) :
    h.natDegree = (p - 1) / 2 ∨ 5 * (p - 1) ≤ 9 * h.natDegree := by
  have hp2 := hp.out.two_le
  obtain ⟨m, hm⟩ := hodd
  have hp3 : 2 < p := by omega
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
  have hdeg := congrArg natDegree heq
  rw [natDegree_mul hu0 hdf0, natDegree_mul hr hf0, hf, hdf, hu] at hdeg
  by_cases hend : h.natDegree = m
  · left
    omega
  right
  let t := h.natDegree - m
  have ht : 0 < t := by unfold t; omega
  have hdr : R.natDegree = 2*t := by unfold t; omega
  by_contra hsmall
  have htr : u.natDegree + 2*t+1 < p := by omega
  have heq' : u * derivative u = (1+R)*u + R*(X^p-X) := by
    rw [hder, mul_add, heq]
    change R * F + u * 1 = (1+R)*u + R*W
    unfold u
    ring
  obtain ⟨A, B, hsq, ha, hb, hda, hdb⟩ :=
    truncate_square u R t heq' hdr (by omega) htr
  obtain ⟨D, hd, hn1, hn2, hdd⟩ :=
    auxiliary u R A B t ht hu0 heq' hsq ha hb hdr hda hdb hp3
  have hbound := gap_bound F u R A D t hr heq hder hd hn1 hn2 hdr hda hdd
  have hmul : 3 ∣ p := ⟨6*t+1, by omega⟩
  rcases (Nat.dvd_prime hp.out).mp hmul with h1 | h2 <;> omega

/-- Denominator-free formulation of the weaker gap with numerator p − 3. -/
theorem proposed_gap (h : (ZMod p)[X]) (hodd : Odd p)
    (hpos : 0 < h.natDegree) (hlt : h.natDegree ≤ p - 1)
    (hsum : ∑ a : ZMod p, (h.eval a).val = p) :
    h.natDegree = (p - 1) / 2 ∨
    18 * ((p - 1) / 2) + (p - 3) ≤ 18 * h.natDegree := by
  have := range_sum_gap h hodd hpos hlt hsum
  omega

end RangeGap
