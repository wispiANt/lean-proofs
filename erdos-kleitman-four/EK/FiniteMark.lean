module

public import EK.FiniteMarkData
public import EK.Finite

@[expose] public section


namespace EK.Finite.Mark

def params (k : Nat) (y : Rat) : Params :=
  if k = 4 then (if y < 4/5 then t0 else t1)
  else if k = 5 then t2 else if k = 6 then t3 else if k = 7 then t4
  else if k = 8 then t5 else if k ≤ 12 then t6 else if k ≤ 15 then t7
  else if k ≤ 31 then t8 else t9

/-- The operator bounds are proved separately in MarksConstants. -/
theorem enclosure (k : Nat) (y : Rat) :
    (params k y).g ≤ (params k y).p ∧ run (params k y) = true := by
  unfold params
  constructor
  · split_ifs <;> decide +kernel
  · split_ifs <;> simp only [check0,check1,check2,check3,check4,check5,check6,check7,check8,check9]

/-- Coverage by successful leaves, in units of 1/S. -/
theorem covers {t : Params} {dep a b c d : Nat} {x y : Rat}
    (h : tree t dep a b c d = true)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    ∃ i j u v : Nat, i ≤ x ∧ x ≤ j ∧ u ≤ y ∧ y ≤ v ∧ leaf t i j u v = true := by
  induction dep generalizing a b c d with
  | zero => exact ⟨a,b,c,d,ha,hb,hc,hd,h⟩
  | succ dep ih =>
    rw [tree] at h
    split at h
    · exact ⟨a,b,c,d,ha,hb,hc,hd,by assumption⟩
    split at h <;> rw [Bool.and_eq_true] at h
    · rcases le_total x (↑((a+b)/2 : Nat)) with hx | hx
      · exact ih h.1 ha hx hc hd
      · exact ih h.2 hx hb hc hd
    · rcases le_total y (↑((c+d)/2 : Nat)) with hy | hy
      · exact ih h.1 ha hb hc hy
      · exact ih h.2 ha hb hy hd

/-- Soundness of the integer test used in place of rounded square roots. -/
theorem below_sound {x y r : Nat} (h : below x y r = true) :
    Real.sqrt x + Real.sqrt y < r := by
  simp only [below, decide_eq_true_eq] at h
  have hxy : x+y ≤ r*r := by
    by_contra! hn
    rw [Nat.sub_sub, Nat.sub_eq_zero_of_le hn.le] at h
    omega
  rw [Nat.sub_sub] at h
  have hr : (4 : ℝ)*x*y < ((r : ℝ)*r-(x+y))*((r : ℝ)*r-(x+y)) := by
    have hreal := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hxy] at hreal
    exact hreal
  have hnn : (x : ℝ)+y ≤ r*r := by exact_mod_cast hxy
  have hs : (2 : ℝ)*Real.sqrt x*Real.sqrt y < (r : ℝ)*r-(x+y) := by
    apply lt_of_mul_self_lt_mul_self₀ (sub_nonneg.mpr hnn)
    rw [show ((2 : ℝ)*Real.sqrt x*Real.sqrt y)*(2*Real.sqrt x*Real.sqrt y) =
          4*(Real.sqrt x)^2*(Real.sqrt y)^2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hr
  apply lt_of_mul_self_lt_mul_self₀ (by positivity)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ y by positivity)]

end EK.Finite.Mark
