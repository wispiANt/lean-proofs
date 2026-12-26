module

public import CrossBiased.Cube

@[expose] public section

/- Two-bias extension of LST/Curve.lean. The odds curve and
the simultaneous product induction are inspired by Wu–Feng,
arXiv:2607.26871v1, §2. -/
namespace CrossBiased
noncomputable section
def den (p q x : ℝ) := p*q + (1-p-q)*x
def curve (p q x : ℝ) := p*q * (1-x) / den p q x
variable {p q x y u v : ℝ}

structure Bias (p q : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hp' : p < 1/2
  hq' : q < 1/2

theorem Bias.symm (h : Bias p q) : Bias q p := ⟨h.hq,h.hp,h.hq',h.hp'⟩
theorem Bias.P (h : Bias p q) : 0 < 1-p := by linarith [h.hp']
theorem Bias.Q (h : Bias p q) : 0 < 1-q := h.symm.P
theorem Bias.delta (h : Bias p q) : 0 < 1-p-q := by linarith [h.hp',h.hq']
theorem Bias.den_pos (h : Bias p q) (hx : 0 ≤ x) : 0 < den p q x :=
  add_pos_of_pos_of_nonneg (mul_pos h.hp h.hq) (mul_nonneg h.delta.le hx)

theorem curve_mix (b : Bias p q) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    (1-q)*curve p q y + q*curve p q x ≤ curve p q ((1-p)*x+p*y) := by
  let m := (1-p)*x+p*y
  have hm : 0 ≤ m := add_nonneg (mul_nonneg b.P.le hx) (mul_nonneg b.hp.le (hx.trans h))
  have dx := b.den_pos hx
  have dy := b.den_pos (hx.trans h)
  have dm := b.den_pos hm
  let c := p*q*((1-p)*(1-q))*(1-p-q) / (den p q x * den p q y * den p q m)
  have hc : 0 < c := div_pos (mul_pos (mul_pos (mul_pos b.hp b.hq)
    (mul_pos b.P b.Q)) b.delta) (mul_pos (mul_pos dx dy) dm)
  have e : curve p q m - ((1-q)*curve p q y+q*curve p q x) =
      c * (y-x) * ((1-p)*(1-q)*x + p*q*(1-y)) := by
    unfold curve c
    field_simp
    unfold den m
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h))
    (add_nonneg (mul_nonneg (mul_pos b.P b.Q).le hx)
    (mul_nonneg (mul_pos b.hp b.hq).le (sub_nonneg.mpr hy))))


def mix (p x y : ℝ) := (1-p)*x+p*y

theorem box (b : Bias p q) (hx : 0 ≤ x) (hxp : x ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q) :
    mix p x (curve q p v) * mix q v (curve p q x) ≤ p*q ∧
    (mix p x (curve q p v) * mix q v (curve p q x) = p*q →
      (x = 0 ∧ v = 0) ∨ (x = p ∧ v = q)) := by
  have hd := b.den_pos hx
  have he := b.symm.den_pos hv
  have hp := b.hp
  have hq := b.hq
  have hP := b.P
  have hQ := b.Q
  have hc := b.delta
  have hp' : 0 < 1-2*p := by linarith [b.hp']
  have hq' : 0 < 1-2*q := by linarith [b.hq']
  have hu := sub_nonneg.mpr hxp
  have hw := sub_nonneg.mpr hvq
  have h₁ : 0 < (1-p)^2-q*(1-q) := by nlinarith [b.hp',sq_nonneg (q-1/2)]
  have h₂ : 0 < (1-q)^2-p*(1-p) := by nlinarith [b.hq',sq_nonneg (p-1/2)]
  have h₃ : 0 < 1-3*p*q := by nlinarith [b.hp',b.hq',mul_pos hp' hq']
  let a := p*(1-p)*(1-2*q)+p^2*q*(1-p-q)
  let c := q*(1-q)*(1-2*p)+q^2*p*(1-p-q)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < c := by unfold c; positivity
  -- Bernstein expansion on [0,p] × [0,q], extracting one square.
  have e : (p*q - mix p x (curve q p v) * mix q v (curve p q x)) *
      (den p q x * den q p v) =
      a*(x*(q-v))^2 + c*(v*(p-x))^2 +
      ((p*q)^2*(x*(q-v)-v*(p-x))^2 +
      p*(1-p)*(1-2*q)*x*(p-x)*(q-v)^2 +
      q*(1-q)*(1-2*p)*v*(q-v)*(p-x)^2 +
      (1-3*p*q)*(1-p-q)*x*(p-x)*v*(q-v) +
      (1-q)*((1-p)^2-q*(1-q))*x*(p-x)*v^2 +
      (1-p)*((1-q)^2-p*(1-p))*v*(q-v)*x^2) := by
    unfold mix curve
    field_simp
    unfold a c den
    ring
  have hle : a*(x*(q-v))^2 + c*(v*(p-x))^2 ≤
      (p*q - mix p x (curve q p v) * mix q v (curve p q x)) *
      (den p q x * den q p v) := by
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have h₄ := mul_nonneg ha.le (sq_nonneg (x*(q-v)))
  have h₅ := mul_nonneg hb.le (sq_nonneg (v*(p-x)))
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left ((add_nonneg h₄ h₅).trans hle)
    (mul_pos hd he)),?_⟩
  intro eq
  rw [eq,sub_self,zero_mul] at hle
  have h₆ : x*(q-v) = 0 := by
    by_contra hn
    linarith only [hle,h₅,mul_pos ha (sq_pos_of_ne_zero hn)]
  have h₇ : v*(p-x) = 0 := by
    by_contra hn
    linarith only [hle,h₄,mul_pos hb (sq_pos_of_ne_zero hn)]
  rcases mul_eq_zero.mp h₆ with h|h <;> rcases mul_eq_zero.mp h₇ with k|k <;>
    first | exact Or.inl ⟨h,k⟩ | exact Or.inr ⟨(sub_eq_zero.mp k).symm,(sub_eq_zero.mp h).symm⟩ | exfalso; linarith

theorem curve_at (b : Bias p q) : curve p q p = q := by
  rw [curve,div_eq_iff (b.den_pos b.hp.le).ne']
  unfold den
  ring

theorem small_mix (b : Bias p q) (hx : 0 ≤ x) (hxp : x ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (h₁ : u ≤ curve p q x) (h₂ : y ≤ curve q p v) :
    mix p x y * mix q v u ≤ p*q ∧ (mix p x y * mix q v u = p*q →
      (x = 0 ∧ v = 0) ∨ (x = p ∧ v = q)) := by
  have hle : mix p x y * mix q v u ≤ mix p x (curve q p v) * mix q v (curve p q x) :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ b.hp.le))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ b.hq.le))
      (add_nonneg (mul_nonneg b.Q.le hv) (mul_nonneg b.hq.le hu))
      (add_nonneg (mul_nonneg b.P.le hx) (mul_nonneg b.hp.le (hy.trans h₂)))
  obtain ⟨h,h'⟩ := box b hx hxp hv hvq
  exact ⟨hle.trans h,fun e => h' (le_antisymm h (e ▸ hle))⟩

theorem large (b : Bias p q) (hx : p < x) (hy : x ≤ y) (hv : 0 ≤ v)
    (h₁ : x*u ≤ p*q) (h₂ : y*v < p*q) (h₃ : y ≤ curve q p v) :
    mix p x y * mix q v u < p*q := by
  have hp := b.hp
  have hq := b.hq
  have xp := hp.trans hx
  have yp := xp.trans_le hy
  have hvq : v ≤ q := by nlinarith [hx.trans_le hy]
  have hbase := (small_mix b hp.le le_rfl hv hvq yp.le hq.le (curve_at b).ge h₃).1
  let F := fun z : ℝ => z*(p*q) - mix p z y * ((1-q)*v*z + q*(p*q))
  have h₄ : 0 ≤ F p := by
    unfold F mix
    unfold mix at hbase
    linarith only [mul_le_mul_of_nonneg_left hbase hp.le]
  have h₅ : 0 < F y := by
    unfold F mix
    linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos yp b.Q)]
  have h₆ : 0 < F x := by
    have e : (y-p)*F x = (y-x)*F p + (x-p)*F y +
        (1-p)*(1-q)*v*(y-p)*(y-x)*(x-p) := by unfold F mix; ring
    have ha := sub_nonneg.mpr hy
    have hb := sub_pos.mpr hx
    have hc := sub_nonneg.mpr (hx.le.trans hy)
    apply pos_of_mul_pos_right _ hc
    rw [e]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg ha h₄) (mul_pos hb h₅))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos b.P b.Q).le hv) hc) ha) hb.le)
  have hmx : 0 < mix p x y := add_pos (mul_pos b.P xp) (mul_pos hp yp)
  apply lt_of_mul_lt_mul_left _ xp.le
  unfold F at h₆
  unfold mix at *
  linarith only [h₆,mul_le_mul_of_nonneg_left h₁ (mul_pos hq hmx).le]
end
end CrossBiased
