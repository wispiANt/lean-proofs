module

public import LST.Splice

@[expose] public section

namespace LST
noncomputable section

structure Widths (a b l r w n k z p P Q R S D E : ℝ) : Prop extends Splice a b l r w n k z where
  pp : 0 < p
  pq : p < 1
  odds : z*(1-p) = p
  Pp : 0 < P
  Qp : 0 < Q
  Dp : 0 < D
  Ep : 0 < E
  westX : (1-p)*P = w*D
  eastX : p*Q = (1-w)*D
  westY : p*S = n*E
  eastY : (1-p)*R = k*E

def Response (l r P Q R S X Y x y : ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → X-u*P = x → y ≤ Y+S*backArc l u) ∧
  (∀ v : ℝ, 0 ≤ v → v ≤ 1 → X+v*Q = x → y ≤ Y-R*arc r v)

def Contact (w a b r P Q X x y t : ℝ) : Prop :=
  (t = 0 ∧ x = X-P ∧ y = X) ∨ (t = 1 ∧ x = X ∧ y = X+Q) ∨
  (x = y ∧ ((t = w ∧ x = X) ∨ r = a*b))

variable {a b l r w n k z p P Q R S D E X Y x y f g t : ℝ}

theorem Widths.join (h : Widths a b l r w n k z p P Q R S D E)
    (hx : Response l r P Q R S X Y x g) (hy : Response l r P Q R S X Y y f)
    (ho : x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : (1-p)*x+p*y = X+(t-w)*D)
    (hj : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → x ≤ X-u*P → y ≤ X+(1-u)*Q) :
    (1-p)*f+p*g ≤ Y+E*(1-arc (a*b) t-k) ∧
    ((1-p)*f+p*g = Y+E*(1-arc (a*b) t-k) → Contact w a b r P Q X x y t) := by
  have hp := h.pp
  have hq := sub_pos.mpr h.pq
  have hP := h.Pp
  have hQ := h.Qp
  have hD := h.Dp
  have hE := h.Ep
  have hz := h.toSplice.zp
  have hw := h.toSplice.wp
  have hw' := sub_pos.mpr h.wu
  have hx0 : X-P ≤ x := by
    by_contra! hn
    have e := hj 1 zero_le_one le_rfl (by linarith)
    simp at e
    linarith only [hm,h.westX,mul_lt_mul_of_pos_left hn hq,mul_le_mul_of_nonneg_left e hp.le,
      mul_nonneg ht hD.le]
  have hy1 : y ≤ X+Q := by
    rcases le_total x X with e|e
    · simpa using hj 0 le_rfl zero_le_one (by simpa)
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [hm,h.eastX,mul_le_mul_of_nonneg_left e hq.le,mul_le_mul_of_nonneg_right ht' hD.le]
  have pP : p*P = z*w*D := by rw [mul_assoc z,← h.westX,← mul_assoc,h.odds]
  have qQ : (1-p)*Q = 1/z*(1-w)*D := by
    apply mul_left_cancel₀ hz.ne'
    rw [← mul_assoc z,h.odds,h.eastX];field_simp
  have pR : p*R = z*k*E := by rw [mul_assoc z,← h.eastY,← mul_assoc,h.odds]
  have qS : (1-p)*S = n/z*E := by
    apply mul_left_cancel₀ hz.ne'
    rw [← mul_assoc z,h.odds,h.westY];field_simp
  have L (s : ℝ) (e : X-P ≤ s) (e' : s ≤ X) :
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ X-u*P = s :=
    ⟨(X-s)/P,div_nonneg (by linarith) hP.le,(div_le_one hP).mpr (by linarith),
      by rw [div_mul_cancel₀ _ hP.ne'];ring⟩
  have T (s : ℝ) (e : X ≤ s) (e' : s ≤ X+Q) :
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ X+u*Q = s :=
    ⟨(s-X)/Q,div_nonneg (by linarith) hQ.le,(div_le_one hQ).mpr (by linarith),
      by rw [div_mul_cancel₀ _ hQ.ne'];ring⟩
  by_cases ey : y ≤ X
  · obtain ⟨u,hu,hu',eu⟩ := L x hx0 (ho.trans ey)
    obtain ⟨v,hv,hv',ev⟩ := L y (hx0.trans ho) ey
    have vu : v ≤ u := (mul_le_mul_iff_left₀ hP).mp (by linarith)
    have et : t = w*(1-(u+z*v)) := by
      apply mul_right_cancel₀ hD.ne'
      linear_combination -hm - (1-p)*eu - p*ev - u*h.westX - v*pP
    have huv : u+z*v ≤ 1 := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hw).mp (et ▸ ht))
    obtain ⟨bb,ee⟩ := h.toSplice.left hv vu rfl huv
    rw [← et] at bb ee
    have low : (1-p)*f+p*g ≤ Y+E*(n*backArc l u+n/z*backArc l v) := by
      linear_combination (1-p)*(hy.1 v hv hv' ev) + p*(hx.1 u hu hu' eu) +
        (backArc l u)*h.westY + (backArc l v)*qS
    refine ⟨low.trans (by gcongr),fun eq => ?_⟩
    obtain ⟨h0,h1⟩ := ee (le_antisymm bb ((mul_le_mul_iff_right₀ hE).mp (by linarith only [eq,low])))
    subst v
    simp at ev h1 et
    rcases h1 with h1|h1
    · subst u; simp at eu et
      exact .inr (.inr ⟨eu.symm.trans ev,.inl ⟨et,eu.symm⟩⟩)
    · subst u; simp at eu et
      exact .inl ⟨et,eu.symm,ev.symm⟩
  by_cases ex : X ≤ x
  · obtain ⟨u,hu,hu',eu⟩ := T x ex (ho.trans hy1)
    obtain ⟨v,hv,hv',ev⟩ := T y (ex.trans ho) hy1
    have uv : u ≤ v := (mul_le_mul_iff_left₀ hQ).mp (by linarith)
    have et : t = w+(1-w)*(v+u/z) := by
      apply mul_right_cancel₀ hD.ne'
      linear_combination -hm - (1-p)*eu - p*ev + u*qQ + v*h.eastX
    have huv : v+u/z ≤ 1 := (mul_le_mul_iff_right₀ hw').mp (by linarith only [et,ht'])
    obtain ⟨bb,ee⟩ := h.toSplice.right hu uv rfl huv
    rw [← et] at bb ee
    have low : (1-p)*f+p*g ≤ Y+E*(-(k*arc r v+z*k*arc r u)) := by
      linear_combination (1-p)*(hy.2 v hv hv' ev) + p*(hx.2 u hu hu' eu) -
        (arc r v)*h.eastY - (arc r u)*pR
    refine ⟨low.trans (by gcongr),fun eq => ?_⟩
    rcases ee (le_antisymm bb ((mul_le_mul_iff_right₀ hE).mp (by linarith only [eq,low]))) with ⟨h0,h1⟩|⟨rfl,e⟩
    · subst u
      simp at eu h1 et
      rcases h1 with h1|h1
      · subst v; simp at ev et
        exact .inr (.inr ⟨eu.symm.trans ev,.inl ⟨et,eu.symm⟩⟩)
      · subst v; simp at ev et
        exact .inr (.inl ⟨by linarith,eu.symm,ev.symm⟩)
    · exact .inr (.inr ⟨eu.symm.trans ev,.inr e⟩)
  obtain ⟨u,hu,hu',eu⟩ := L x hx0 (not_le.mp ex).le
  obtain ⟨v,hv,hv',ev⟩ := T y (not_le.mp ey).le hy1
  have huv : u+v ≤ 1 := by
    have e := hj u hu hu' eu.ge
    have hl : v ≤ 1-u := (mul_le_mul_iff_left₀ hQ).mp (by linarith)
    linarith
  have et : t = w*(1-u)+(1-w)*v := by
    apply mul_right_cancel₀ hD.ne'
    linear_combination -hm - (1-p)*eu - p*ev - u*h.westX + v*h.eastX
  have uu := lt_of_le_of_ne hu (by intro e;rw [← e] at eu;simp at eu;exact ex eu.le)
  have vv := lt_of_le_of_ne hv (by intro e;rw [← e] at ev;simp at ev;exact ey ev.ge)
  have lt : (1-p)*f+p*g < Y+E*(1-arc (a*b) t-k) := by
    linear_combination (1-p)*(hy.2 v hv hv' ev) + p*(hx.1 u hu hu' eu) -
      (arc r v)*h.eastY + (backArc l u)*h.westY + E*(h.toSplice.across uu vv huv et)
  exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
end
end LST
