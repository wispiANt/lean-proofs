module

public import Myers.RectRegion

@[expose] public section

/-! The first three rectangle tests. All parameters are exact rationals. -/
namespace Myers.Rect

variable {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ} {σ : ℚ → ℚ → ℚ}
  (H : Props U A Z l σ) {L R m n u b : ℚ}

theorem Chord.avg {g : ℚ → ℚ} (hg : Chord g) (h0 : g 0 = 0)
    {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) : a * g b ≤ b * g a := by
  have hb := ha.trans_le hab
  have h := hg 0 b (a/b) le_rfl hb.le (by positivity) ((div_le_one hb).2 hab)
  simp only [mix,h0,mul_zero,zero_add,div_mul_cancel₀ _ hb.ne'] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h
  exact h.trans_eq (mul_comm _ _)

theorem win_phi {z : ℚ} (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ht : U (u+2*b) ≤ U ((1-z)*b) + A (u+z*b) b + A (z*b) (u+b)) : Win U A u b := by
  refine ⟨(1-z)*b, mul_nonneg (by linarith) hb, ?_, ?_⟩
  · nlinarith
  · rw [show u+b-(1-z)*b = u+z*b by ring,show b-(1-z)*b=z*b by ring,
        show u+b+b=u+2*b by ring]
    exact sub_nonneg.mpr ht

include H

theorem tangent_after {x y z : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    U z ≤ U y + l x * (z-y) :=
  (H.U_tan y z (hx.trans hxy) ((hx.trans hxy).trans hyz)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (H.l_anti _ _ hx hxy) (sub_nonneg.mpr hyz)) _)

theorem test1 (hL : 0 ≤ L) (hu : L ≤ u) (hu' : u ≤ R) (hb : 0 < b) (hb' : b ≤ n)
    (hc : 2*n*l L ≤ A n R) : Win U A u b := by
  have u0 := hL.trans hu
  have h := (H.A_chord u u0).avg (by rw [H.A_eq,H.U_zero,H.Z_zero _ u0]; ring) hb hb'
  have hn := hb.trans_le hb'
  have h1 : 2*b*l L ≤ A b u := by
    apply le_of_mul_le_mul_left _ hn
    refine le_trans ?_ h
    have h2 := mul_le_mul_of_nonneg_left (hc.trans (H.A_anti n u R hn.le u0 hu')) hb.le
    exact (show n * (2*b*l L) = b * (2*n*l L) by ring).trans_le h2
  have h2 := tangent_after H hL hu (show u ≤ u+2*b by linarith)
  apply win_phi (z := 0) hb.le le_rfl (by norm_num)
  simp only [sub_zero, one_mul, zero_mul, add_zero, H.A_eq,H.Z_zero _ (show 0 ≤ u+b by linarith),
    H.U_zero]
  rw [H.A_eq,H.Z_symm] at h1
  linarith

theorem test2 {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ u+b) (hu : u ≤ R) (hm : 0 < m)
    (hb : m ≤ b) (hb' : b ≤ n)
    (hc : n*(m*l x + 2*Z m (R+n)) ≤ U n * m) : Win U A u b := by
  have ha := hx.trans hx'
  have hb0 := hm.trans_le hb
  have hn := hb0.trans_le hb'
  have h1 := H.U_chord.avg H.U_zero hb0 hb'
  have h2 := (H.Z_chord (u+b) ha).avg (H.Z_zero _ ha) hm hb
  have h3 := H.A_anti m (u+b) (R+n) hm.le ha (add_le_add hu hb')
  rw [H.A_eq,H.A_eq] at h3
  have h4 : b*l x + 2*Z b (u+b) ≤ U b := by
    apply le_of_mul_le_mul_left _ (mul_pos hm hn)
    linear_combination b * hc + m * h1 + 2*n * h2 + 2*n*b * h3
  have h5 := tangent_after H hx hx' (show u+b ≤ u+b+b by linarith)
  refine ⟨0,le_rfl,hb0.le,?_⟩
  rw [H.U_zero,sub_zero,sub_zero,H.A_eq,H.A_eq,H.Z_symm (u+b) b]
  linarith

theorem test3 {z : ℚ} (hL : 0 ≤ L) (hu : L ≤ u) (hu' : u ≤ R) (hm : 0 ≤ m)
    (hb : m ≤ b) (hb' : b ≤ n) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hc : U (R+2*n) ≤ U ((1-z)*m) + A (L+z*m) n + A (z*m) (R+n)) : Win U A u b := by
  have hb0 := hm.trans hb
  have hu0 := hL.trans hu
  have h1 := mul_le_mul_of_nonneg_left hb hz
  have h2 := H.A_anti (L+z*m) b n (by positivity) hb0 hb'
  have h3 := H.A_anti (z*m) (u+b) (R+n) (by positivity) (by positivity) (add_le_add hu' hb')
  apply win_phi hb0 hz hz'
  refine (H.U_mono _ _ (by positivity) (show u+2*b ≤ R+2*n by linarith)).trans (hc.trans ?_)
  exact add_le_add (add_le_add (H.U_mono _ _ (mul_nonneg (by linarith) hm)
    (mul_le_mul_of_nonneg_left hb (by linarith)))
    (h2.trans (H.A_mono _ _ _ (by positivity) (add_le_add hu h1) hb0)))
    (h3.trans (H.A_mono _ _ _ (by positivity) h1 (by positivity)))

end Myers.Rect
