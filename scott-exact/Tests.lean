module

public import ManyEarly

@[expose] public section

open Set
noncomputable section
namespace TwoColours
variable {r : ℕ} (C : Clock r)

/-- Section 6.1, using upper bounds in place of suprema.
K and c may be chosen locally for the pair of arguments. -/
structure ManyTest (R : ℝ → ℝ) (z : Prices) (dh m : ℝ → ℝ) (δ X Y : ℝ) : Prop where
  delta : δ ∈ Ico (0:ℝ) 1
  cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ
  xn : 0 ≤ X
  yn : 0 ≤ Y
  early : ∀ v ∈ Ioo (0:ℝ) 1, ∀ p ∈ Ioo (0:ℝ) 1, v ≤ p →
    ∃ K c : ℝ, R p * eta C p * ((1-p)/(1-v))^2 ≤ K ∧ 1 ≤ c ∧ 1 ≤ 3*(1-theta C v)*c ∧
      2 * scaleB C m 2 v * c * (eta C v*(1-eta C v+r*eta C v/2)+dh v*K) ≤ X
  late : ∀ k, 2 ≤ k → k ≤ r-1 → ∀ p ∈ Ioo (0:ℝ) 1,
    ratio C p * R p * theta C p^2 * widen C z k p^(r-1-2) ≤ Y
  total : (1+Real.sqrt (((r-1-2:ℕ):ℝ)*δ/(1-δ)))*(X+Y) ≤ 127/128

structure OneTest (R : ℝ → ℝ) (z : Prices) (dh dy m : ℝ → ℝ) (D : ℕ → ℝ) : Prop where
  bound : ∀ j < r-1, ∀ l p p' : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ p' → p' < 1 →
    ((r-1-1).choose j:ℝ) *
      (averageCost C R z dh dy m 1 j l p + ell C R z 1 (j+1) p') ≤ D j
  total : (∑ j ∈ Finset.range (r-1), D j) ≤ 127/128

variable {C} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ}
    {δ X Y : ℝ} {D : ℕ → ℝ}

theorem ManyTest.joint (test : ManyTest C R z dh m δ X Y)
    (one : OneTest C R z dh dy m D) (shape : Shape C R z) (s : SmoothClock C dh dy m)
    (hr : 2 ≤ r) :
    JointTest C R z dh dy m (fun a b =>
      if a = 1 then D b else Binomial.envelope (r-1-a) b δ * (X+Y)) := by
  constructor
  · intro a ha har b hb l p q hl hlp hp hlq hq
    split
    next he =>
      subst a
      simpa [Nat.add_comm 1 b] using one.bound b (by omega) l p q hl hlp hp hlq hq
    next he =>
      have ha' : 2 ≤ a := by omega
      have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
      have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlq,hq⟩
      have hn := (Binomial.nn (r-1-a) b (show (0:ℝ) ∈ Icc 0 1 by simp)).trans
        (Binomial.majorant _ _ ⟨le_rfl,test.delta.1⟩)
      rw [mul_add,← mul_assoc,mul_add]
      refine add_le_add (shape.pointwise s (by omega) (by omega) hl hlp hp
        (mul_nonneg hn test.xn) ?_) ?_
      · intro v hv
        have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hv.1,hv.2.trans hp⟩
        obtain ⟨K,c,hk,hc,hc',hu⟩ := test.early v hv' p hp' hv.2.le
        exact (shape.many_early s ha' har hb hv' hp' hv.2.le (test.cap _ hv') test.delta.2
          hk hc hc').trans (mul_le_mul_of_nonneg_left hu hn)
      · exact (shape.many_late ha' har hb hq' (test.cap _ hq') test.delta.2 le_rfl).trans
          (mul_le_mul_of_nonneg_left (test.late (a+b) (by omega) (by omega) q hq') hn)
  · intro a ha har
    by_cases he : a = 1
    · subst a
      simpa [show r-1-1+1 = r-1 by omega] using one.total
    · simp only [ite_eq_right he,← Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg test.xn test.yn)) test.total
      refine (Binomial.sum_envelope _ test.delta.1 test.delta.2).trans ?_
      exact add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r-1-a ≤ r-1-2 by omega)) test.delta.1)
        (sub_pos.mpr test.delta.2).le))

theorem weighted_of_tests (hr : 5 ≤ r) (shape : Shape C R z) (s : SmoothClock C dh dy m)
    (budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p))
    (many : ManyTest C R z dh m δ X Y) (one : OneTest C R z dh dy m D) :
    Weighted r :=
  weighted_of_joint (by omega) <| joint_of_bill <| bill_of_residual <| residual_of_scalar <|
    (many.joint one shape s (by omega)).scalar shape s budget price

end TwoColours
