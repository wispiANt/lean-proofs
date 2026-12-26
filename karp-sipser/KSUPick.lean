module
public import KSUglobal
@[expose] public section
namespace Pin
open KSScalar Set
noncomputable section
variable {c x y u w d : ℝ}

private theorem chord (hc : 0 < c) (h : x < y) (e : g c x - g c y = y-x) :
    c*g c y < 1 ∧ 1 < c*g c x := by
  have a : c*(y-x) ≠ 0 := (mul_pos hc (sub_pos.mpr h)).ne'
  have b := mul_lt_mul_of_pos_left (Real.add_one_lt_exp a) (g_pos c y)
  have q : g c y * Real.exp (c*(y-x)) = g c x := by
    unfold g; rw [← Real.exp_add]; congr 1; ring
  rw [q] at b
  have t := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr a)) (g_pos c x)
  have z : g c x * Real.exp (-(c*(y-x))) = g c y := by
    unfold g; rw [← Real.exp_add]; congr 1; ring
  rw [z] at t
  constructor
  · exact lt_of_mul_lt_mul_right (show c*g c y * (y-x) < 1*(y-x) by nlinarith) (sub_nonneg.mpr h.le)
  · exact lt_of_mul_lt_mul_right (show 1*(y-x) < c*g c x * (y-x) by nlinarith) (sub_nonneg.mpr h.le)

theorem pick (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (xu : x ≤ u) (yu : y ≤ u) (uw : u ≤ w) (dxy : d + u = x + y)
    (fx : w + d - x = g c x) (fy : w + d - y = g c y)
    (fu : w + d - u = g c u) (fw : d = g c w)
    (lo : score c (alpha c) (beta c) ≤ x + (1+c*x)*g c x - 1) :
    min x y ≤ alpha c := by
  have aux (z : ℝ) (a : z = g c x) (b : x = g c z) :
      x = alpha c ∧ z = beta c ∨ x = beta c ∧ z = alpha c := by
    apply exact_selection hc hne b a
    unfold score at *
    rw [a]
    linarith
  rcases uw.eq_or_lt with e|e
  · rcases aux y (by linarith) (by linarith) with r|r
    · exact (min_le_left _ _).trans r.1.le
    exact (min_le_right _ _).trans r.2.le
  have hg := (chord hc e (show g c u - g c w = w-u by linarith)).2
  have xi : x = u := xu.eq_or_lt.resolve_right fun h =>
    hg.not_ge (chord hc h (by linarith)).1.le
  have yi : y = u := yu.eq_or_lt.resolve_right fun h =>
    hg.not_ge (chord hc h (by linarith)).1.le
  rcases aux w (by linarith) (by linarith) with r|r
  · exact (min_le_left _ _).trans r.1.le
  exact (min_le_left _ _).trans (by linarith)

def error (c x y u w d : ℝ) := max |w+d-x-g c x| (max |w+d-y-g c y|
  (max |w+d-u-g c u| (max |d-g c w|
    (score c (alpha c) (beta c) - (x+(1+c*x)*g c x-1)))))

open Filter Topology in
theorem pick_approx (hc : 0 < c) (hne : c ≠ Real.exp 1) {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x y u w d : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ d → d ≤ x →
      x ≤ u → y ≤ u → u ≤ w → w ≤ 1 → d + u = x+y →
      error c x y u w d ≤ η → min x y ≤ alpha c + ε := by
  let A := {p : ℝ × ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.2.2 ∧
    p.2.2.2.2 ≤ p.1 ∧ p.1 ≤ p.2.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2.1 ∧
    p.2.2.2.1 ≤ 1 ∧ p.2.2.2.2 + p.2.2.1 = p.1+p.2.1 ∧ alpha c + ε ≤ min p.1 p.2.1}
  let f := fun p : ℝ × ℝ × ℝ × ℝ × ℝ => error c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have cf : Continuous f := by unfold f error g; fun_prop
  have closed : IsClosed A := by
    unfold A
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  have compact : IsCompact A := by
    have h := isCompact_Icc (a := (0:ℝ)) (b := 1)
    apply (h.prod (h.prod (h.prod (h.prod h)))).of_isClosed_subset closed
    rintro ⟨x,y,u,w,d⟩ ⟨a,b,k,l,o,p,q,r,_⟩
    simp only [mem_prod,mem_Icc]
    dsimp only at *
    exact ⟨⟨a,by linarith⟩,⟨b,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,r⟩,k,by linarith⟩
  by_cases e : A.Nonempty
  · obtain ⟨⟨x,y,u,w,d⟩,a,h⟩ := compact.exists_isMinOn e cf.continuousOn
    have pos : 0 < error c x y u w d := by
      by_contra! bad
      obtain ⟨_,_,_,_,xu,yu,uw,_,dxy,z⟩ := a
      simp only [error,max_le_iff,abs_nonpos_iff,sub_eq_zero,sub_nonpos] at bad
      obtain ⟨fx,fy,fu,fw,lo⟩ := bad
      have b := pick hc hne xu yu uw dxy fx fy fu fw lo
      exact (not_le_of_gt (lt_add_of_pos_right _ he)) (z.trans b)
    refine ⟨_,half_pos pos,?_⟩
    intro a b l r t a1 a2 a3 a4 a5 a6 a7 a8 a9 b1
    by_contra! no
    exact (half_lt_self pos).not_ge ((h (show (a,b,l,r,t) ∈ A from
      ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,no.le⟩)).trans b1)
  exact ⟨1,one_pos,fun a b l r t a1 a2 a3 a4 a5 a6 a7 a8 a9 _ =>
    le_of_not_gt fun no => e ⟨(a,b,l,r,t),a1,a2,a3,a4,a5,a6,a7,a8,a9,no.le⟩⟩
end
end Pin
