module

public import CurveCheck

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
noncomputable section
namespace AllColours.Bounded.Data

variable {r h : ℕ} {a b d w p v : ℝ} (P : Data r a b d w)
include P

lemma scale_left {T : Fr} (htop : a/b ≤ T.val) (hh : r ≤ h) (ha : p ≤ a) :
    Entropy.scale (r-1) p ≤ (T.mul (nat (h-1))).val := by
  have hx : p/(1-p) ≤ a/b := div_le_div₀ P.ha.le ha P.hb (by linarith [P.sum])
  have ht : max 1 (p/(1-p)) ≤ T.val := max_le (by linarith [P.lo]) (hx.trans htop)
  rw [Entropy.scale,vmul,vnat,mul_comm]
  exact mul_le_mul ht (Nat.cast_le.mpr (by omega)) (by positivity) T.nn

lemma left_budget (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hd : d ≤ v) (hl : p ≤ v) (ha : v ≤ a) : P.clock.τ p ≤ Large.tau0 r a b v := by
  change tau r a b d p ≤ _
  rw [tau]
  split
  next g =>
    apply le_trans _ (P.near_le P.di hv (.inl ⟨hd,ha⟩))
    exact mul_le_of_le_one_right (Large.budget0 P.ha P.hb P.sum P.lo P.di r).1.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos P.lam_pos.le
        (sub_nonpos.mpr g.le)))
  exact P.near_le hp hv (.inl ⟨hl,ha⟩)

theorem left_price {x y l u t z R T : Fr} (htop : a/b ≤ T.val) (hh : r ≤ h)
    (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hd : d ≤ v) (hl : p ≤ v) (ha : v ≤ a) (hs : coord r a b v = x.val-y.val)
    (hu : b/a ∈ Icc l.val u.val) (hu1 : u.val ≤ 1)
    (ok : chordQ h x y l t && chordQ h x y u t &&
      priceQ (T.mul (nat (h-1))) t z R) :
    Large.price P.clock p ≤ R.val := by
  obtain ⟨⟨left,right⟩,price⟩ := (show (_ ∧ _) ∧ _ from by
    simpa only [Bool.and_eq_true] using ok)
  have hn := P.rank
  have hh' : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have h0 : x.val-y.val < h := by
    rw [← hs]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) P.hb.le)) hh'
  obtain ⟨h1,h2⟩ := chordQ_ok hh' h0 (hu.1.trans (hu.2.trans hu1)) left
  obtain ⟨h3,h4⟩ := chordQ_ok hh' h0 hu1 right
  have he := P.curve_cell hh hv hd hv (.inl ⟨le_rfl,ha⟩) hs hu h1 h3 h2 h4
  change tau r a b d v ≤ _ at he
  rw [tau,ite_eq_right (not_lt.mpr hd)] at he
  apply priceQ_ok hp (P.scale_left htop hh (hl.trans ha)) _
    ((P.left_budget hp hv hd hl ha).trans he) price
  have : 0 < h-1 := by omega
  have ht : 0 < T.val := by linarith [P.lo]
  rw [vmul,vnat]
  positivity

end AllColours.Bounded.Data
