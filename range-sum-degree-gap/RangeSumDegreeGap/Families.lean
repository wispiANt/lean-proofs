module

public import RangeSumDegreeGap.RangeGap
public import RangeSumDegreeGap.Endpoint

@[expose] public section

open Polynomial
namespace RangeGap
variable {p : ℕ} [hp : Fact p.Prime]

def Exceptional (h : (ZMod p)[X]) : Prop :=
  ∃ a b : ZMod p, a ≠ 0 ∧
    (h = 1 + (C a * X + C b)^((p-1)/2) ∨
     h = C ((2 : ZMod p)⁻¹) * (1 + (C a * X + C b)^((p-1)/2)))

private theorem sign_power (ho : Odd p) {z : ZMod p} (hz : z ≠ 0) :
    z ^ ((p-1)/2) = 1 ∨ z ^ ((p-1)/2) = -1 := by
  apply sq_eq_one_iff.mp
  obtain ⟨k,hk⟩ := ho
  rw [← pow_mul, show (p-1)/2*2 = p-1 by omega, ZMod.pow_card_sub_one_eq_one hz]

private theorem flip_power (ho : Odd p) :
    ∃ z : ZMod p, z ≠ 0 ∧ z ^ ((p-1)/2) = -1 := by
  have hp2 := hp.out.two_le
  obtain ⟨k,hk⟩ := ho
  obtain ⟨u,hu⟩ := exists_pow_ne_one_of_isCyclic (G := (ZMod p)ˣ)
    (k := (p-1)/2) (by omega) (by rw [Nat.card_eq_fintype_card,ZMod.card_units]; omega)
  exact ⟨u,u.ne_zero,(sign_power ⟨k,hk⟩ u.ne_zero).resolve_left
    (fun eq => hu (Units.ext (by simpa using eq)))⟩

private noncomputable def scale (a : ZMod p) (ha : a ≠ 0) : ZMod p ≃ ZMod p where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := by simp [ha]
  right_inv x := by simp [ha]

theorem paired_sum (ho : Odd p) (a c b : ZMod p) :
    2 * (∑ x : ZMod p, (a+c*(x-b)^((p-1)/2)).val) =
    2 * a.val + (p-1)*((a+c).val+(a-c).val) := by
  obtain ⟨z,hz,hneg⟩ := flip_power ho
  let f (x : ZMod p) := (a+c*x^((p-1)/2)).val
  have hp2 := hp.out.two_le
  have hm : (p-1)/2 ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have htrans : (∑ x : ZMod p, (a+c*(x-b)^((p-1)/2)).val) = ∑ x, f x := by
    simpa [f,sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-b)) f
  rw [htrans, two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (scale z hz) f]
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have he : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      f x + f ((scale z hz) x) = (a+c).val+(a-c).val := by
    intro x hx
    change f x + f (z*x) = _
    unfold f
    rw [mul_pow,hneg]
    rcases sign_power ho (Finset.mem_erase.mp hx).1 with h|h
    · simp [h,sub_eq_add_neg]
    · simp [h,sub_eq_add_neg,add_comm]
  rw [Finset.sum_const_nat he, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]
  change f 0 + f (z*0) + _ = _
  simp [f,zero_pow hm,two_mul]

private theorem half_val (ho : Odd p) :
    2 * ((2 : ZMod p)⁻¹).val = p+1 := by
  obtain ⟨k,hk⟩ := ho
  have hp2 := hp.out.two_le
  have he : ((k+1 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_mul,
      show 2 * (k+1) = p+1 by omega, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  rw [← he, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem values (ho : Odd p) (a c : ZMod p) (ha0 : a ≠ 0) (hc : c ≠ 0)
    (h : 2*p = 2*a.val + (p-1)*((a+c).val + (a-c).val)) :
    (a = 1 ∨ a = (2 : ZMod p)⁻¹) ∧ (c = a ∨ c = -a) := by
  have hp2 := hp.out.two_le
  have hp3 : p ≥ 3 := by obtain ⟨k,hk⟩ := ho; omega
  have ha := a.val_lt
  have hsum : (a+c).val + (a-c).val ≤ 2 := by
    by_contra! hx
    have h3 := Nat.mul_le_mul_left (p-1) hx
    have := mt (ZMod.val_eq_zero a).mp ha0
    omega
  have h0 : (a+c).val + (a-c).val ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    omega
  have h1 : a = 1 ∨ a = (2 : ZMod p)⁻¹ := by
    rcases (show (a+c).val + (a-c).val = 1 ∨ (a+c).val + (a-c).val = 2 by omega) with he|he
    · rw [he,mul_one] at h
      right
      apply ZMod.val_injective
      have := half_val ho
      omega
    · rw [he] at h
      left
      apply (ZMod.val_eq_one (by omega) a).mp
      omega
  refine ⟨h1, ?_⟩
  by_cases hx : (a-c).val = 0
  · exact Or.inl (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hx)).symm
  by_cases hy : (a+c).val = 0
  · right
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (ZMod.val_eq_zero _).mp hy)
  have he : (a+c).val + (a-c).val = 2 := by omega
  rw [he] at h
  have hz : a+c = a := ZMod.val_injective p (by omega)
  exact (hc (add_eq_left.mp hz)).elim

theorem classify (h : (ZMod p)[X]) (ho : Odd p)
    (hd : h.natDegree = (p-1)/2) (hs : ∑ x : ZMod p, (h.eval x).val = p) :
    Exceptional h := by
  have hp2 := hp.out.two_le
  by_cases hp5 : 5 ≤ p
  · obtain ⟨a,c,b,ha,hc,he⟩ := endpoint_shape h ho hp5 hd hs
    rw [he] at hs
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X] at hs
    have hpair := paired_sum ho a c b
    rw [hs] at hpair
    obtain ⟨ha',hc'⟩ := values ho a c ha hc hpair
    have hscale : ∃ z : ZMod p, z ≠ 0 ∧ c = a * z ^ ((p-1)/2) := by
      rcases hc' with e|e
      · exact ⟨1,one_ne_zero,by simp [e]⟩
      · obtain ⟨z,hz,hneg⟩ := flip_power ho
        exact ⟨z,hz,by rw [hneg,e,mul_neg_one]⟩
    obtain ⟨z,hz,hcz⟩ := hscale
    refine ⟨z,-(z*b),hz,?_⟩
    rw [he, hcz, map_mul, C_pow, map_neg, map_mul,
      show C z * X + -(C z * C b) = C z * (X - C b) by ring, mul_pow]
    rcases ha' with e|e
    · left; rw [e,map_one]; ring
    · right; rw [e]; ring
  · have hm : (p-1)/2 = 1 := by obtain ⟨k,hk⟩ := ho; omega
    have h1 : h.natDegree = 1 := by omega
    have hne : h ≠ 0 := ne_zero_of_natDegree_gt (show 0 < h.natDegree by omega)
    refine ⟨h.leadingCoeff, h.coeff 0 - 1, leadingCoeff_ne_zero.mpr hne, Or.inl ?_⟩
    rw [hm, pow_one, map_sub, map_one]
    calc
      h = C h.leadingCoeff * X + C (h.coeff 0) :=
        eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree hne,h1]; rfl)
      _ = _ := by ring

theorem gap_outside_families (h : (ZMod p)[X]) (ho : Odd p)
    (hpos : 0 < h.natDegree) (hlt : h.natDegree ≤ p-1)
    (hs : ∑ x : ZMod p, (h.eval x).val = p) (hne : ¬ Exceptional h) :
    5*(p-1) ≤ 9*h.natDegree :=
  (range_sum_gap h ho hpos hlt hs).resolve_left fun hd => hne (classify h ho hd hs)

private theorem half_mul (ho : Odd p) : (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by
  have hp2 := hp.out.two_le
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    intro d
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    obtain ⟨k,hk⟩ := ho
    omega
  rw [← two_mul,mul_inv_cancel₀ h2]

theorem exceptional_iff (h : (ZMod p)[X]) (ho : Odd p) :
    Exceptional h ↔ h.natDegree = (p-1)/2 ∧ (∑ x : ZMod p, (h.eval x).val) = p := by
  refine ⟨?_, fun ⟨hd,hs⟩ => classify h ho hd hs⟩
  rintro ⟨a,b,ha,he⟩
  have hp2 := hp.out.two_le
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho; omega
  have haux : ∃ c : ZMod p, (c = 1 ∨ c = 2⁻¹) ∧
      h = C c * (1 + (C a * X + C b)^((p-1)/2)) := by
    rcases he with e|e
    · exact ⟨1,Or.inl rfl,by rw [map_one,one_mul,e]⟩
    · exact ⟨_,Or.inr rfl,e⟩
  obtain ⟨c,hc,hform⟩ := haux
  have hc0 : c ≠ 0 := by
    rcases hc with e|e
    · rw [e]; exact one_ne_zero
    · intro hz
      have := half_val ho
      rw [← e,hz,ZMod.val_zero] at this
      omega
  rw [hform]
  constructor
  · have hlin : (C a * X + C b).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X]
      rw [natDegree_C,natDegree_C_mul ha,natDegree_X]; decide
    rw [natDegree_C_mul hc0,natDegree_add_eq_right_of_natDegree_lt,natDegree_pow,hlin,mul_one]
    rw [natDegree_one,natDegree_pow,hlin]; omega
  · let f (y : ZMod p) := (c+c*y^((p-1)/2)).val
    have hf : ∑ y, f y = p := by
      have hv := paired_sum ho c c 0
      simp only [sub_zero,sub_self,ZMod.val_zero,add_zero] at hv
      unfold f
      rcases hc with e|e
      · rw [e] at hv
        have htwo : (1+1 : ZMod p).val = 2 := by
          rw [one_add_one_eq_two, ← Nat.cast_ofNat (R := ZMod p) (n := 2)]
          exact ZMod.val_natCast_of_lt (show 2 < p by omega)
        rw [htwo,(ZMod.val_eq_one (by omega) _).mpr rfl] at hv
        rw [e]; omega
      · rw [e,half_mul ho,(ZMod.val_eq_one (by omega) _).mpr rfl] at hv
        have := half_val ho
        rw [e]; omega
    have ht := Equiv.sum_comp ((scale a ha).trans (Equiv.addRight b)) f
    refine Eq.trans ?_ (ht.trans hf)
    apply Finset.sum_congr rfl
    intro x _
    simp [f,scale,mul_add]

/-- KMNS Problem 5.1 for nonconstant polynomials, with no degree restriction. -/
theorem uniform_gap (h : (ZMod p)[X]) (ho : Odd p)
    (hpos : 0 < h.natDegree) (hs : ∑ x : ZMod p, (h.eval x).val = p)
    (hne : ¬ Exceptional h) : 5*(p-1) ≤ 9*h.natDegree := by
  by_cases hlt : h.natDegree ≤ p-1
  · exact gap_outside_families h ho hpos hlt hs hne
  · omega
end RangeGap
