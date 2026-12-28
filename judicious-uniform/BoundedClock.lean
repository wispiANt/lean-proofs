module

public import Tangent

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory intervalIntegral
noncomputable section
namespace AllColours.Bounded

def B (r : ℕ) (a b d w p : ℝ) := weight r a b d p / ramp a w p ^ (r-1)
def drag (r : ℕ) (a w p : ℝ) := (↑(r-1:ℕ):ℝ) * slope a w p / ramp a w p
def growth (r : ℕ) (a b d w p : ℝ) := speed r a b d p - drag r a w p

namespace Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w)
include P

lemma sp (hp : p ∈ Ioo (0:ℝ) 1) : 0 < speed r a b d p := by
  unfold speed lambda
  split
  next h =>
    linarith [div_le_div_of_nonneg_left P.rank_pos.le hp.1 h.le,P.rate_pos P.di]
  exact P.rate_pos hp

lemma gp (hp : p ∈ Ioo (0:ℝ) 1) : 0 < growth r a b d w p := by
  unfold growth drag
  rcases le_total p a with h|h
  · simpa [(P.left h).2] using P.sp hp
  rw [speed,ite_eq_right (not_lt.mpr (P.da.le.trans h)),sub_pos]
  have he := P.rate_mono P.ap hp h
  rw [P.at_a] at he
  have hn : (↑(r-1:ℕ):ℝ) < r := by exact_mod_cast (show r-1 < r by have := P.rank; omega)
  refine lt_of_lt_of_le ?_ he
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) (P.sn p).2).trans_lt hn)
      (P.rp p)) (div_le_div_of_nonneg_left P.rank_pos.le P.ha (h.trans (P.above p)))

omit P in
lemma hc : Continuous (ramp a w) := continuous_iff_continuousAt.mpr
  fun p => (ramp_der a w p).continuousAt

lemma bc : ContinuousOn (B r a b d w) (Ico 0 1) :=
  P.wc.div ((hc (a := a) (w := w)).continuousOn.pow _) (fun v _ => pow_ne_zero _ (P.rp v).ne')

lemma bp (hp : p ∈ Ioo (0:ℝ) 1) : 0 < B r a b d w p := by
  rw [B,P.weq hp]
  exact div_pos (div_pos (pow_pos hp.1 _) (P.tau_spec hp).1) (pow_pos (P.rp p) _)

lemma hd (p : ℝ) : HasDerivAt (fun v => ramp a w v ^ (r-1))
    (drag r a w p * ramp a w p^(r-1)) p := by
  refine ((ramp_der a w p).pow (r-1)).congr_deriv ?_
  have := P.rp p
  have he : ramp a w p^(r-1-1)*ramp a w p = ramp a w p^(r-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := P.rank; omega)]
  unfold drag
  field_simp
  linear_combination (↑(r-1:ℕ):ℝ)*slope a w p*he

lemma bd (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (B r a b d w) (B r a b d w p * growth r a b d w p) (Ioi p) p := by
  have := P.rp p
  refine ((P.wd hp).div (P.hd p).hasDerivWithinAt (by positivity)).congr_deriv ?_
  unfold B growth
  field_simp

lemma bm : StrictMonoOn (B r a b d w) (Ico 0 1) := by
  intro x hx y hy hxy
  have sub : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1 hy.2.le
  have hc := P.bc.mono (show Icc x y ⊆ Ico (0:ℝ) 1 from
    fun _ hv => ⟨hx.1.trans hv.1,hv.2.trans_lt hy.2⟩)
  have hd := fun v (hv : v ∈ Ioo x y) => P.bd (sub hv)
  have hn := fun v (hv : v ∈ Ioo x y) => mul_pos (P.bp (sub hv)) (P.gp (sub hv))
  have hi := integrableOn_deriv_right_of_nonneg hc hd (fun v hv => (hn v hv).le)
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mpr hi
  have h := intervalIntegral_pos_of_pos_on he hn hxy
  rw [integral_eq_sub_of_hasDeriv_right_of_le hxy.le hc hd he] at h
  exact sub_pos.mp h

def clock : Clock r where
  h := ramp a w
  B := B r a b d w
  τ := tau r a b d
  hc := (hc (a := a) (w := w)).continuousOn
  bc := P.bc
  hm := P.hm.monotoneOn _
  bm := P.bm
  h0 := P.rp _
  h1 := (P.right P.endpt.le).1
  b0 := by have := P.rank; simp [B,weight,P.dp,zero_pow (by omega : r ≠ 0)]
  above := fun p _ => P.above p
  budget := fun _ hp => P.tau_spec hp
  scale := fun _ hp => by rw [B,P.weq hp,div_div]

def density (p : ℝ) := P.clock.β p * growth r a b d w p + drag r a w p * ramp a w p^(r-1)

lemma mass : Mass P.clock P.density := by
  constructor
  · intro v hv
    have hb := P.bp hv
    have hd : HasDerivWithinAt P.clock.β (-(P.clock.β v*growth r a b d w v)) (Ioi v) v := by
      change HasDerivWithinAt (fun x => 1/B r a b d w x) (-(1/B r a b d w v * _)) _ _
      simp only [one_div]
      refine ((P.bd hv).inv hb.ne').congr_deriv ?_
      field_simp
    refine ((hd.sub (P.hd v).hasDerivWithinAt).neg).congr_deriv ?_
    unfold density
    ring
  · intro v hv
    have hβ : 0 < P.clock.β v := one_div_pos.mpr (P.bp hv)
    have := P.gp hv
    have := (P.sn v).1
    have := P.rp v
    unfold density drag
    positivity

end Data
end AllColours.Bounded
