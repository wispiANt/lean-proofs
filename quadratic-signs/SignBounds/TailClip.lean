module
public import SignBounds.TailBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Tail

def inverseOK (j u h r m : ℕ) : Bool :=
  decide (j = 0) ||
    (testLam j u && decide (m ≤ u) && decide (h*D < m*r+u*(D-r)))

theorem invert (P : State) {j u h r m : ℕ} (hw : inverseOK j u h r m)
    (hm : (m:ℝ) ≤ lam P.a) (hmass : mass P.x P.d ≤ (r:ℝ)) (hr : r ≤ D)
    (hh : P.s ≤ h) : (j:ℝ) ≤ P.b := by
  simp only [inverseOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  rcases hw with rfl|⟨⟨hj,hmu⟩,hu⟩
  · simpa using P.hb0
  by_contra! hb
  have hc := weighted_bound P.four hm (lam_lower hj P.hb hb.le) hmu hmass hr
  have hu' : (h:ℝ)*D < m*r+u*(D-r) := by
    rw [← Nat.cast_sub hr]
    exact_mod_cast hu
  linarith only [hc,hu',mul_le_mul_of_nonneg_right hh Dpos.le]

theorem five_zero {dh : ℕ} : Five dh 0 0 12000000 := by
  intro P hd hl hh
  have hm : (0:ℝ) ≤ lam P.c := by
    have h := lam_lower (q := D) (m := 0) (by decide) P.hc P.hc
    simpa using h
  have hn : (0:ℝ) ≤ lam P.e := by
    have h := lam_lower (q := D) (m := 0) (by decide) P.he P.he
    simpa using h
  have hmass : mass P.y P.d ≤ (D:ℝ) := by
    exact mass_upper (a := 12000000) (b := 3600000) (by decide) P.hy P.hd
      (by simpa using P.hy') (by simpa using P.hd')
  have h := P.five
  have h0 := mul_nonneg (mass_nonneg P.y P.d) hm
  have h1 := mul_nonneg (sub_nonneg.mpr hmass) hn
  simp only [Nat.cast_zero]
  exact le_of_mul_le_mul_left (by linarith only [h,h0,h1]) Dpos

def clipOK (dh v l h t z : ℕ) : Bool :=
  decide (v < l) && decide (l ≤ h) &&
    (decide (dh*v*(h+4*t-v) < (l-v)^2*(D-dh)) ||
     decide (dh*(D*v*(h+t-v)+4*t*(h+4*t)*z) < D*(l-v)^2*(D-dh)))

theorem clip (P : State) {dh v l h t z : ℕ} (hw : clipOK dh v l h t z)
    (hd : P.d ≤ dh) (hdh : dh < D) (hl : (l:ℝ) ≤ P.s) (hh : P.s ≤ h)
    (ht : P.t ≤ t) (hz : P.μ ≤ z) (hvs : 10800000-3*P.d ≤ v) : False := by
  simp only [clipOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hvl,hlh⟩,hw⟩ := hw
  have hvl' : (v:ℝ) < l := by exact_mod_cast hvl
  have hd' : (dh:ℝ) < D := by exact_mod_cast hdh
  have ht0 := P.ht
  have hs0 := P.hs
  have hz0 := P.hm
  have hd0 := P.hd
  have hvs' := hvl'.trans_le hl
  have h1 : ((l:ℝ)-v)^2*(D-dh) ≤ (P.s-v)^2*(D-P.d) := by
    gcongr
  obtain ⟨hv1,hv2⟩ := P.variance v hvs hvs'
  rcases hw with hw|hw
  · have ha : (dh:ℝ)*v*(h+4*t-v) < (l-v)^2*(D-dh) := by
      rw [← Nat.cast_sub hvl.le, ← Nat.cast_sub hdh.le]
      have hsub : ((h+4*t-v : ℕ):ℝ) = (h:ℝ)+4*t-v := by
        rw [Nat.cast_sub (show v ≤ h+4*t by omega)]
        push_cast
        rfl
      rw [← hsub]
      exact_mod_cast hw
    have h2 : P.d*v*(P.s+4*P.t-v) ≤ (dh:ℝ)*v*(h+4*t-v) := by
      gcongr; linarith
    exact ha.not_ge (h1.trans (hv1.trans h2))
  · have ha : (dh:ℝ)*(D*v*(h+t-v)+4*t*(h+4*t)*z) < D*(l-v)^2*(D-dh) := by
      rw [← Nat.cast_sub hvl.le, ← Nat.cast_sub hdh.le]
      have hsub : ((h+t-v : ℕ):ℝ) = (h:ℝ)+t-v := by
        rw [Nat.cast_sub (show v ≤ h+t by omega)]
        push_cast
        rfl
      rw [← hsub]
      exact_mod_cast hw
    have h2 : P.d*(D*v*(P.s+P.t-v)+4*P.t*(P.s+4*P.t)*P.μ) ≤
        (dh:ℝ)*(D*v*(h+t-v)+4*t*(h+4*t)*z) := by
      have hpos : 0 ≤ P.s+P.t-v := by linarith
      gcongr
    linarith only [ha, hv2, h2, mul_le_mul_of_nonneg_left h1 Dpos.le]

def accept (dl dh xl xh sl sh q p m n r l h v u j z t f : ℕ) : Bool :=
  basic dl dh xl xh sl sh q p m n r l h v &&
    inverseOK j u h r m && decide (16*D ≤ 16*(z+xl)+15*j) &&
    (decide (2*D ≤ l+4*t) || decide (h ≤ f+t)) && clipOK dh v l h t z

theorem clipped {dl dh xl xh sl sh : ℕ} (q p m n r l h v u j z t f : ℕ)
    (h5 : Five dh f 0 12000000) (hw : accept dl dh xl xh sl sh q p m n r l h v u j z t f) :
    Box dl dh xl xh sl sh := by
  intro P hd hd' hx hx' hs hs'
  simp only [accept, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5'⟩ := hw
  obtain ⟨hl,hh,hvs,hm,hmass,hr,hdh⟩ := tighten h1 P hd hd' hx hx' hs hs'
  have hb := invert P h2 hm hmass hr hh
  have hz : P.μ ≤ z := by
    have : 16*(D:ℝ) ≤ 16*(z+xl)+15*j := by exact_mod_cast h3
    linarith only [this, P.hm', hb, hx]
  have ht : P.t ≤ t := by
    rcases h4 with h4|h4
    · have : 2*(D:ℝ) ≤ l+4*t := by exact_mod_cast h4
      linarith only [this, P.hst, hl]
    · have : (h:ℝ) ≤ f+t := by exact_mod_cast h4
      have hf := h5 P hd' (by simpa using P.hy) (by simpa using P.hy')
      linarith only [hf, hh, this]
  exact clip P h5' hd' hdh hl hh ht hz hvs

end QuadraticSigns.Tail
