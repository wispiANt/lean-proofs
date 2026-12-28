module

public import RankPower

@[expose] public section

open Set
noncomputable section
namespace AllColours.Bounded

/-- u is reciprocal odds. At a fixed scaled position s, the normalized
clock budget has a convex numerator and a positive affine denominator. -/
def curve (r : ℕ) (u s : ℝ) := scaled r (s*u) / (1-u+u/scaled r (-s))

variable {r h : ℕ} {u v s x l t : ℝ}

lemma curve_chord (hu : u ∈ Icc l v) (hu0 : 0 < u) (hu1 : u < 1)
    (hs : 0 < scaled r (-s)) (hl : 0 ≤ 1+s*l/r) (hv : 0 ≤ 1+s*v/r)
    (left : scaled r (s*l) ≤ t*(1-l+l/scaled r (-s)))
    (right : scaled r (s*v) ≤ t*(1-v+v/scaled r (-s))) :
    curve r u s ≤ t := by
  apply (div_le_iff₀ (add_pos (sub_pos.mpr hu1) (div_pos hu0 hs))).mpr
  rw [← segment_eq_Icc (hu.1.trans hu.2)] at hu
  obtain ⟨a,b,ha,hb,hab,e⟩ := hu
  simp only [smul_eq_mul] at e
  subst u
  have hh := (convexOn_pow (𝕜 := ℝ) r).2 (mem_Ici.mpr hl) (mem_Ici.mpr hv) ha hb hab
  simp only [smul_eq_mul] at hh
  unfold scaled
  rw [show 1+s*(a*l+b*v)/r = a*(1+s*l/r)+b*(1+s*v/r) by linear_combination -hab]
  apply hh.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left left ha) (mul_le_mul_of_nonneg_left right hb)).trans
  unfold scaled
  exact le_of_eq (by linear_combination t*hab)

lemma curve_rank (hr : 0 < r) (hh : r ≤ h) (hu : 0 < u) (hu1 : u < 1)
    (hs : s < r) (hl : -(r:ℝ) < s*u) : curve r u s ≤ curve h u s := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs' : -(r:ℝ) < -s := by linarith
  have hp : 0 < scaled r (-s) := pow_pos (base_pos hr' hs') _
  have hw := scaled_mono hr hh hs' le_rfl
  have h0 := sub_pos.mpr hu1
  have hb := scaled_mono hr hh hl le_rfl
  have hc : 0 < scaled h (s*u) := (pow_pos (base_pos hr' hl) r).trans_le hb
  exact div_le_div₀ hc.le hb (add_pos h0 (div_pos hu (hp.trans_le hw)))
    (add_le_add le_rfl (div_le_div_of_nonneg_left hu.le hp hw))

lemma Data.curve_eq {a b d w p : ℝ} (P : Data r a b d w) (hp : p < 1) :
    Large.tau0 r a b p = curve r (b/a) (Data.coord r a b p) := by
  have ha := P.ha
  have hb := P.hb
  have hr := P.rank_pos
  have hq := sub_pos.mpr hp
  have he : 1 + Data.coord r a b p * (b/a) / r = p/a := by unfold Data.coord; field_simp; ring
  have he' : 1 + -Data.coord r a b p / r = (1-p)/b := by
    rw [neg_div,← sub_eq_add_neg]; exact (P.coord_eq p).1
  rw [Large.tau0,curve,scaled,scaled,he,he',show (1-p)/b = (b/(1-p))⁻¹ by rw [inv_div],
    inv_pow,div_inv_eq_mul]
  congr 1
  field_simp
  ring

end AllColours.Bounded
