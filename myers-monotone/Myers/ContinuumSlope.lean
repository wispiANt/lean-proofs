module

public import Myers.ContinuumBeta

@[expose] public section

noncomputable section
namespace Myers.K7.Limit

/-! In the odd case sigma is a tangent to the power function with its
contact point clipped to the interval [0,q]. In the even case use
constant lower bounds on the same interval. -/

def incline (o : Bool) (s : ℕ) (a : ℝ) := if o then (s+1)*a^s else 0

def support (o : Bool) (s : ℕ) (q a : ℝ) :=
  a^(s+o.toNat) + incline o s a * (q-a)

def contact (o : Bool) (s : ℕ) (q w : ℝ) := support o s q (min q w)

variable (o : Bool) (s : ℕ)

theorem incline_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    incline o s a ≤ incline o s b := by
  unfold incline
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by positivity)
  · exact le_rfl

theorem incline_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ incline o s a := by
  unfold incline;split <;> positivity

theorem incline_span {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    incline o s a * (c-b) ≤ c^(s+o.toNat) - b^(s+o.toNat) := by
  rcases hbc.eq_or_lt with rfl|hbc
  · simp
  cases o with
  | false =>
    simp only [incline,Bool.false_eq_true,ite_false,zero_mul]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (ha.trans hab) hbc.le _)
  | true =>
    have hd (x : ℝ) (_ : x ∈ Set.Ioo b c) :
        HasDerivAt (fun y => y^(s+1)) (incline true s x) x := by
      simpa [incline] using! (hasDerivAt_id' x).pow (s+1)
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _ hbc (by fun_prop) hd
    have hh := incline_mono true s ha (hab.trans hx.1.le)
    rw [e] at hh
    exact (le_div_iff₀ (sub_pos.mpr hbc)).mp hh

theorem support_le {a q : ℝ} (ha : 0 ≤ a) (haq : a ≤ q) :
    support o s q a ≤ q^(s+o.toNat) := by
  unfold support
  linarith only [incline_span o s ha le_rfl haq]

theorem support_mono {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbq : b ≤ q) :
    support o s q a ≤ support o s q b := by
  unfold support
  linarith only [incline_span o s ha le_rfl hab,
    mul_le_mul_of_nonneg_right (incline_mono o s ha hab) (sub_nonneg.mpr hbq)]

theorem contact_le {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) :
    contact o s q w ≤ q^(s+o.toNat) :=
  support_le o s (le_min hq hw) (min_le_left _ _)

theorem contact_nn {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) :
    0 ≤ contact o s q w :=
  add_nonneg (pow_nonneg (le_min hq hw) _) (mul_nonneg (incline_nn o s (le_min hq hw))
    (sub_nonneg.mpr (min_le_left _ _)))

theorem contact_w {q w w' : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hww : w ≤ w') :
    contact o s q w ≤ contact o s q w' :=
  support_mono o s (le_min hq hw) (min_le_min_left _ hww) (min_le_left _ _)

theorem contact_q {q q' w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hqq : q ≤ q') :
    contact o s q w ≤ contact o s q' w := by
  refine le_trans ?_ (support_mono o s (le_min hq hw) (min_le_min_right _ hqq)
    (min_le_left _ w))
  unfold contact support
  gcongr
  exact incline_nn _ _ (le_min hq hw)

theorem gap_q {q q' w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (hqq : q ≤ q') :
    q^(s+o.toNat)-contact o s q w ≤ q'^(s+o.toNat)-contact o s q' w := by
  rcases le_total q w with h|h
  · have h₁ : contact o s q w = q^(s+o.toNat) := by simp [contact,support,min_eq_left h]
    rw [h₁,sub_self]
    exact sub_nonneg.mpr (contact_le o s (hq.trans hqq) hw)
  · unfold contact support
    rw [min_eq_right h,min_eq_right (h.trans hqq)]
    linarith only [incline_span o s hw h hqq]

def radial (s : ℕ) (x : ℝ) := max 0 (2-rt s x)

theorem sigma_contact (hs : 0 < s) {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    sigma0 o s y x = contact o s (radial s x) (rt s y) := by
  unfold sigma0 contact support radial
  split
  next h =>
    have hw := rt_nonneg s hy
    rw [max_eq_right (by linarith),min_eq_right (by linarith)]
    cases o <;> simp [incline,pow_succ,rt_pow hs hy]; ring
  next h =>
    rw [min_eq_left (max_le (rt_nonneg s hy) (by linarith))]
    simp [ell0,grad]

end Myers.K7.Limit
end
