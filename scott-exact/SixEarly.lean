module

public import SixSuffix
public import FiniteCut

@[expose] public section

/-! Transfer rows for the single-intersection early bound. -/
open MeasureTheory Set
noncomputable section
namespace TwoColours.Cells

variable {r j : ℕ} {C : Clock r} {dh dy m R : ℝ → ℝ} {p v α K : ℝ}
  {u : Prices}

structure TransferRow where
  D : ℝ
  T : ℝ
  dlo : ℝ
  dhi : ℝ

def TransferRow.covers (a : TransferRow) (C : Clock r) (dh m : ℝ → ℝ) (j : ℕ) (v : ℝ) :=
  singleD C dh m j v ≤ a.D ∧ singleT C dh m j v ≤ a.T ∧
    a.dlo ≤ mu C m v ∧ mu C m v ≤ a.dhi

def TransferRow.rate (a : TransferRow) (α K : ℝ) :=
  (a.D-α)*a.dlo + K*(a.T*a.dhi)

lemma TransferRow.bound (s : SmoothClock C dh dy m) (hv : v ∈ Ioo (0:ℝ) 1)
    {a : TransferRow} (h : a.covers C dh m j v) (ha : a.D ≤ α)
    (hk0 : 0 ≤ K) :
    (singleD C dh m j v - α + K*singleT C dh m j v)*mu C m v ≤ a.rate α K := by
  obtain ⟨hd,ht,hl,hu⟩ := h
  have hm := (s.mu_pos hv).le
  have ht0 := s.t_nn j hv
  rw [add_mul,mul_assoc _ (singleT _ _ _ _ _) _,rate]
  exact add_le_add ((mul_le_mul_of_nonneg_right (sub_le_sub hd (le_refl α)) hm).trans
    (mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr ha)))
    (mul_le_mul_of_nonneg_left (mul_le_mul ht hu hm (ht0.trans ht)) hk0)

lemma backlog_scale {t : ℝ} (ht : 0 ≤ t) (cost : ℕ → ℝ) (n : ℕ) :
    backlog (fun i => t * cost i) n = t * backlog cost n := by
  induction n with
  | zero => simp [backlog]
  | succ n ih =>
    rw [backlog,ih,backlog,mul_max_of_nonneg _ _ ht,mul_zero,mul_add]

/-- If the proposed transfer reaches the atom at zero, the ordinary
bound suffices. Otherwise use the signed suffix scan and charge only
the part beyond the cutoff. Z need only bound RW from above, since
the excess at zero price is nonpositive and the payment is linear. -/
theorem early_scan (a : Proposals u) (s : SmoothClock C dh dy m)
    (hs : StrictMonoOn C.h (Icc 0 1)) (hj : j ≠ 0)
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ α)
    (anti : AntitoneOn (eta C) (Ico 0 1))
    (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p)
    {n : ℕ} (x : ℕ → ℝ) (row : ℕ → TransferRow)
    (h0 : 0 ≤ x 0) (hi : Monotone x) (hx : p ∈ Icc (x n) (x (n+1)))
    {Z : ℝ} (hzr : R p * singleW C j p ≤ Z) (hk : singleW C j p + Z ≤ K)
    (tiny : ∀ v ∈ Ioo 0 (x 0), singleM C m j v +
      R p * singleW C j p * singleT C dh m j v ≤ α)
    (cover : ∀ i ≤ n, (row i).D ≤ α ∧
      ∀ v ∈ Ioo (x i) (x (i+1)), v < p → (row i).covers C dh m j v)
    (cost : ℕ → ℝ)
    (upper : ∀ i ≤ n, (row i).rate α K * (x (i+1)-x i) ≤ cost i)
    (paid : let y := 1-(1-C.h p)*stretch r u j p
            C.h 0 < y → backlog cost n + max 0 (cost n) ≤ Z *
              (transferPrimitive r j (C.h p) - transferPrimitive r j y)) :
    EarlyTest C R (cuts C u) dh m j p α := by
  obtain ⟨c,hc,hz⟩ := cut_exists a C j hp
  refine Or.inr ⟨hm,c,hc,hz,?_⟩
  intro l hl
  have hc0 := hl.1.trans hl.2
  have hch := hs (by simp) ⟨hc.1,hc.2.trans hp.2.le⟩ hc0
  rw [cuts,ite_eq_right hj] at hz
  have hy : 1-(1-C.h p)*stretch r u j p = C.h c := by
    rcases min_choice (1-C.h 0) ((1-C.h p)*stretch r u j p) with h|h <;> linarith
  have hpay := paid (by rwa [hy])
  rw [hy] at hpay
  have hsh := shape a anti nn
  have hw : 0 ≤ singleW C j p := by
    have hy0 := eta_nn C hp
    have hq := sub_pos.mpr hp.2
    unfold singleW
    positivity
  have hrw := mul_nonneg (nn _ hp) hw
  have hk0 := (add_nonneg hw (hrw.trans hzr)).trans hk
  obtain ⟨t,ht,ht1,he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ R p * singleW C j p = t*Z := by
    rcases (hrw.trans hzr).eq_or_lt with h|h
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    exact ⟨_,div_nonneg hrw h.le,(div_le_one h).mpr hzr,(div_mul_cancel₀ _ h.ne').symm⟩
  let f := excess C R dh m j p α
  have htiny : ∀ v ∈ Ioo 0 (x 0), f v ≤ 0 := by
    intro v hv
    have hvp := hv.2.trans_le ((hi (Nat.zero_le n)).trans hx.1)
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hvp.trans hp.2⟩
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [tiny v hv,hsh.ordinary (j := j) s hv' hp hvp.le])
      (s.mu_pos hv').le
  have hcell (i : ℕ) (h : i ≤ n) (v : ℝ) (hv : v ∈ Ioo (x i) (x (i+1)))
      (hvp : v < p) : f v ≤ t * (row i).rate α K := by
    have hv' : v ∈ Ioo (0:ℝ) 1 :=
      ⟨(h0.trans (hi (Nat.zero_le i))).trans_lt hv.1,hvp.trans hp.2⟩
    have hbase := (hsh.ordinary (j := j) s hv' hp hvp.le).trans (hm v hv')
    have hfull := TransferRow.bound s hv' ((cover i h).2 v hv hvp) (cover i h).1 hk0
    have hd := s.t_nn j hv'
    have hm0 := (s.mu_pos hv').le
    apply le_trans _ (mul_le_mul_of_nonneg_left hfull ht)
    unfold f excess
    rw [show (1+R p)*singleW C j p = singleW C j p + t*Z by rw [← he]; ring]
    calc
      _ ≤ (t * (singleD C dh m j v - α + K * singleT C dh m j v)) * mu C m v := by
        apply mul_le_mul_of_nonneg_right _ hm0
        linarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hbase),
          mul_nonneg ht (mul_nonneg (sub_nonneg.mpr hk) hd)]
      _ = _ := by ring
  have bound (i) (h : i ≤ n) :
      t * (row i).rate α K * (x (i+1)-x i) ≤ t * cost i := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (upper i h) ht
  have hpre := suffix_scan (u := fun i => t * (row i).rate α K) (n := n)
    (cost := fun i => t * cost i) htiny (fun i h => ⟨hi (by omega),
      fun v hv => hcell i h.le v hv (hv.2.trans_le ((hi h).trans hx.1)),bound i h.le⟩)
  have hend := hpre.partial_cell hx (fun v hv =>
    hcell n le_rfl v ⟨hv.1,hv.2.trans_le hx.2⟩ hv.2) (bound n le_rfl)
  rw [integral_Icc_eq_integral_Ioc]
  apply (hend.2 l ⟨hl.1,hl.2.le.trans hc.2⟩).trans
  rw [backlog_scale ht,payment,he,mul_assoc t Z,← mul_zero t,← mul_max_of_nonneg _ _ ht,← mul_add]
  exact mul_le_mul_of_nonneg_left hpay ht

/-- Exact rank-six transfer integrals. A is the lower endpoint, q the
distance from the upper endpoint to 1, and d the interval width.
Every coefficient is nonnegative, so three lower bounds suffice. -/
def gapOne (A q d : ℝ) :=
  (280*A^4*q^3*d +
    (560*A^3*q^3 + 420*A^4*q^2)*d^2 +
    (560*A^2*q^3 + 560*A^3*q^2 + 280*A^4*q)*d^3 +
    (280*A*q^3 + 420*A^2*q^2 + 280*A^3*q + 70*A^4)*d^4 +
    56*(q+A)^3*d^5 + 28*(q+A)^2*d^6 + 8*(q+A)*d^7 + d^8) / 280

def gapTwo (A q d : ℝ) :=
  (105*A^4*q^2*d +
    (210*A^3*q^2 + 105*A^4*q)*d^2 +
    (210*A^2*q^2 + 140*A^3*q + 35*A^4)*d^3 +
    (105*A*q^2 + 105*A^2*q + 35*A^3)*d^4 +
    21*(q+A)^2*d^5 + 7*(q+A)*d^6 + d^7) / 105

private lemma intEight (x : ℝ) :
    primitive 8 4 x = x^5/5 - x^6/2 + 3*x^7/7 - x^8/8 := by
  have a := late_identity (n := 8) (j := 5) (by decide) x
  have b := late_identity (n := 8) (j := 6) (by decide) x
  have c := late_identity (n := 8) (j := 7) (by decide) x
  have d := late_identity (n := 8) (j := 8) (by decide) x
  norm_num at a b c d
  linarith only [a,b,c,d]

private lemma intSeven (x : ℝ) :
    primitive 7 4 x = x^5/5 - x^6/3 + x^7/7 := by
  have a := late_identity (n := 7) (j := 5) (by decide) x
  have b := late_identity (n := 7) (j := 6) (by decide) x
  have c := late_identity (n := 7) (j := 7) (by decide) x
  norm_num at a b c
  linarith only [a,b,c]

lemma gapOne_eq (x y : ℝ) :
    transferPrimitive 6 1 x - transferPrimitive 6 1 y =
      transferFactor 6 1 * gapOne y (1-x) (x-y) := by
  change transferFactor 6 1 * primitive 8 4 x - transferFactor 6 1 * primitive 8 4 y = _
  rw [← mul_sub,intEight,intEight]
  congr 1
  unfold gapOne
  ring

lemma gapTwo_eq (x y : ℝ) :
    transferPrimitive 6 2 x - transferPrimitive 6 2 y =
      transferFactor 6 2 * gapTwo y (1-x) (x-y) := by
  change transferFactor 6 2 * primitive 7 4 x - transferFactor 6 2 * primitive 7 4 y = _
  rw [← mul_sub,intSeven,intSeven]
  congr 1
  unfold gapTwo
  ring

theorem gapOne_le {x y A q d : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ha' : A ≤ y) (hq' : q ≤ 1-x) (hd' : d ≤ x-y) :
    transferFactor 6 1 * gapOne A q d ≤ transferPrimitive 6 1 x - transferPrimitive 6 1 y := by
  rw [gapOne_eq]
  apply mul_le_mul_of_nonneg_left _ (by unfold transferFactor; positivity)
  have := ha.trans ha'
  have := hq.trans hq'
  have := hd.trans hd'
  unfold gapOne
  gcongr

theorem gapTwo_le {x y A q d : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ha' : A ≤ y) (hq' : q ≤ 1-x) (hd' : d ≤ x-y) :
    transferFactor 6 2 * gapTwo A q d ≤ transferPrimitive 6 2 x - transferPrimitive 6 2 y := by
  rw [gapTwo_eq]
  apply mul_le_mul_of_nonneg_left _ (by unfold transferFactor; positivity)
  have := ha.trans ha'
  have := hq.trans hq'
  have := hd.trans hd'
  unfold gapTwo
  gcongr

end TwoColours.Cells
