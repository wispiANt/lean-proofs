module

public import ManyTerminal

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r k i : ℕ} {a b d w v p δ : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

def F (v : ℝ) := max 1 (1 / (3*(1-eta P.clock v/P.clock.h v)))
def high (p v : ℝ) :=
  let z := eta P.clock v
  2*P.pref v*P.F v/P.clock.h v *
    (P.A v*z*(1-z) + max 0 (P.signed v)*z^2/2 + slope a w v*P.terminal R p v)
def low (p : ℝ) := P.A p*R p*(eta P.clock p/P.clock.h p)^2

lemma theta_range (hv : v ∈ Ioo (0:ℝ) 1) (hz : eta P.clock v < 1) :
    eta P.clock v/P.clock.h v ∈ Ico (0:ℝ) 1 := by
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  have he : P.clock.h v = v+(1-v)*eta P.clock v := by
    have := sub_pos.mpr hv.2
    unfold eta
    field_simp
    ring
  exact ⟨div_nonneg (P.en hv) hh.le,(div_lt_one hh).mpr
    (by linarith [mul_pos hv.1 (sub_pos.mpr hz)])⟩

lemma early_many (hk : 2 ≤ k) (hi : k+i ≤ r-1) (hd : δ < 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p)
    (hr : 0 ≤ R p) (he : eta P.clock v ≤ δ) :
    P.early R k i p v ≤ Binomial.envelope (r-1-k) i δ * P.high R p v := by
  have hz := he.trans_lt hd
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  have ht := P.theta_range hv hz
  have hf : 1 ≤ 3*(1-eta P.clock v/P.clock.h v)*P.F v := by
    rw [← div_le_iff₀' (mul_pos (by norm_num) (sub_pos.mpr ht.2))]
    exact le_max_right _ _
  have hθ := theta_bound ht (le_max_left _ _) hf (k-2)
  rw [show (↑(k-2:ℕ):ℝ)+2 = k by rw [Nat.cast_sub hk]; norm_num] at hθ
  change (k:ℝ)*_ ≤ 2*P.F v at hθ
  obtain ⟨hn,hx⟩ := P.terminal_bound R hk hv hp h hr hz i
  have hb := many_kernel hk hi ⟨P.en hv,he⟩ hd (P.an hv) (P.sn v).1 hn hx (c := P.signed v)
  have hw := P.pn hv
  have hm := env_nn (r-1-k) i ((P.en hv).trans he)
  have ha := P.an hv
  have hy := P.en hv
  have hs := (P.sn v).1
  have hu := sub_pos.mpr hz
  rw [early,mult,mul_comm (↑((r-1-k).choose i):ℝ),← mul_assoc,mul_assoc
    (P.pref v / _ * (k:ℝ)),ord]
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  unfold high
  dsimp only
  rw [show k-1 = k-2+1 by omega,pow_succ]
  rw [div_pow] at hθ
  apply le_trans _ (mul_le_mul_of_nonneg_left hθ
    (show 0 ≤ Binomial.envelope (r-1-k) i δ * P.pref v / P.clock.h v *
     (P.A v*eta P.clock v*(1-eta P.clock v) + max 0 (P.signed v)*eta P.clock v^2/2 +
      slope a w v*P.terminal R p v) by positivity) |>.trans_eq (by ring))
  exact le_of_eq (by ring)

lemma late_many (hk : 2 ≤ k) (hd : δ < 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ R p) (he : eta P.clock p ≤ δ) (i : ℕ) :
    P.late R k i p ≤ Binomial.envelope (r-1-k) i δ * P.low R p := by
  have ht := P.theta_range hp (he.trans_lt hd)
  have hz := P.en hp
  have ha := P.an hp
  have hf := ht.1
  rw [P.late_mass R hp (.inl (by omega)),mul_comm]
  exact mul_le_mul (Binomial.majorant _ _ ⟨hz,he⟩)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1 ht.2.le hk) (mul_nonneg ha hr))
    (by positivity) (env_nn _ _ (hz.trans he))

end AllColours.Bounded.Data
