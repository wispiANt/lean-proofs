module
public import SignBounds.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Tail

def Box (dl dh xl xh sl sh : ℕ) : Prop :=
  ∀ P : State, dl ≤ P.d → P.d ≤ dh → xl ≤ P.x → P.x ≤ xh → sl ≤ P.s → P.s ≤ sh → False

theorem splitD {dl dh xl xh sl sh : ℕ} (mid : ℕ)
    (ha : Box dl mid xl xh sl sh) (hb : Box mid dh xl xh sl sh) : Box dl dh xl xh sl sh := by
  intro P hd hd' hx hx' hs hs'
  rcases le_total P.d (mid:ℝ) with h|h
  · exact ha P hd h hx hx' hs hs'
  · exact hb P h hd' hx hx' hs hs'

theorem splitX {dl dh xl xh sl sh : ℕ} (mid : ℕ)
    (ha : Box dl dh xl mid sl sh) (hb : Box dl dh mid xh sl sh) : Box dl dh xl xh sl sh := by
  intro P hd hd' hx hx' hs hs'
  rcases le_total P.x (mid:ℝ) with h|h
  · exact ha P hd hd' hx h hs hs'
  · exact hb P hd hd' h hx' hs hs'

theorem splitS {dl dh xl xh sl sh : ℕ} (mid : ℕ)
    (ha : Box dl dh xl xh sl mid) (hb : Box dl dh xl xh mid sh) : Box dl dh xl xh sl sh := by
  intro P hd hd' hx hx' hs hs'
  rcases le_total P.s (mid:ℝ) with h|h
  · exact ha P hd hd' hx hx' hs h
  · exact hb P hd hd' hx hx' h hs'

def basic (dl dh xl xh sl sh q p m n r l h v : ℕ) : Bool :=
  decide (v+3*dl = 10800000) && decide (dh < D) &&
  decide (16*xh ≤ 15*q) &&
  (decide (q ≤ p) || decide (16*D ≤ 15*p + 16*xl)) &&
  testLam q m && testLam p n && testMass xh dh r && decide (m ≤ n) &&
  (decide (l ≤ sl) || decide (l*D ≤ m*r+n*(D-r))) &&
  (decide (sh ≤ h) || (decide (v ≤ h) && decide (2*D*v*dh ≤ (h-v)^2*(D-dh))))

theorem coarse (P : State) {v h dh : ℕ} (hvs : 10800000-3*P.d ≤ v)
    (hv : v ≤ h) (hd : P.d ≤ dh) (hdh : dh < D)
    (ht : 2*D*v*dh ≤ (h-v)^2*(D-dh)) : P.s ≤ h := by
  have hv' : (v:ℝ) ≤ h := by exact_mod_cast hv
  have hd' : (dh:ℝ) < D := by exact_mod_cast hdh
  have ht' : 2*(D:ℝ)*v*dh ≤ (h-v)^2*(D-dh) := by
    rw [← Nat.cast_sub hv, ← Nat.cast_sub hdh.le]
    exact_mod_cast ht
  by_contra! hs
  have hsl := hv'.trans_lt hs
  have ht1 := (P.variance v hvs hsl).1
  have hh : ((h:ℝ)-v)^2*(D-dh) < (P.s-v)^2*(D-P.d) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hd D) (sq_nonneg _))
    apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hd')
    exact pow_lt_pow_left₀ (sub_lt_sub_right hs _) (sub_nonneg.mpr hv') (by decide)
  have bound : P.d*v*(P.s+4*P.t-v) ≤ 2*D*v*dh := by
    have := P.hd
    calc
      _ ≤ P.d*v*(2*D) :=
        mul_le_mul_of_nonneg_left (by linarith [P.hst, show (0:ℝ) ≤ v by positivity]) (by positivity)
      _ ≤ (dh:ℝ)*v*(2*D) := by gcongr
      _ = _ := by ring
  linarith only [ht1, bound, hh, ht']

theorem tighten {dl dh xl xh sl sh q p m n r l h v : ℕ}
    (hw : basic dl dh xl xh sl sh q p m n r l h v)
    (P : State) (hd : dl ≤ P.d) (hd' : P.d ≤ dh) (hx : xl ≤ P.x) (hx' : P.x ≤ xh)
    (hs : sl ≤ P.s) (hs' : P.s ≤ sh) :
    (l:ℝ) ≤ P.s ∧ P.s ≤ h ∧ 10800000-3*P.d ≤ v ∧ (m:ℝ) ≤ lam P.a ∧
      mass P.x P.d ≤ (r:ℝ) ∧ r ≤ D ∧ dh < D := by
  simp only [basic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hdh⟩,hq⟩,hp⟩,hm⟩,hn⟩,hr⟩,hmn⟩,hl⟩,hh⟩ := hw
  have hvs : 10800000-3*P.d ≤ v := by
    have : (v:ℝ)+3*dl = 10800000 := by exact_mod_cast hv
    linarith
  have ha : P.a ≤ q := by
    have : 16*(xh:ℝ) ≤ 15*q := by exact_mod_cast hq
    linarith [P.ha']
  have hb : P.b ≤ p := by
    rcases hp with hp|hp
    · exact (P.hb'.trans ha).trans (by exact_mod_cast hp)
    · have : 16*(D:ℝ) ≤ 15*p+16*xl := by exact_mod_cast hp
      linarith [P.hb'']
  have hr' : r ≤ D := by
    simp only [testMass, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1.2
  have hm' := lam_lower hm P.ha ha
  have hmass := mass_upper hr (show 0 ≤ P.x by linarith [P.hx]) P.hd hx' hd'
  refine ⟨?_,?_,hvs,hm',hmass,hr',hdh⟩
  · rcases hl with hl|hl
    · exact le_trans (by exact_mod_cast hl) hs
    · have hc := weighted_bound P.four hm' (lam_lower hn P.hb hb) hmn hmass hr'
      have hl' : (l:ℝ)*D ≤ m*r+n*(D-r) := by
        rw [← Nat.cast_sub hr']
        exact_mod_cast hl
      exact le_of_mul_le_mul_right (by linarith only [hc,hl']) Dpos
  · rcases hh with hh|⟨hh,ht⟩
    · exact hs'.trans (by exact_mod_cast hh)
    · exact coarse P hvs hh hd' hdh ht

theorem empty {dl dh xl xh sl sh : ℕ} (q p m n r l h v : ℕ)
    (hw : basic dl dh xl xh sl sh q p m n r l h v && decide (h < l)) :
    Box dl dh xl xh sl sh := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  intro P hd hd' hx hx' hs hs'
  have hb := tighten hw.1 P hd hd' hx hx' hs hs'
  exact hw.2.not_ge (by exact_mod_cast hb.1.trans hb.2.1)

end QuadraticSigns.Tail
