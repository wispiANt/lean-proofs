module

public import FixedProof.Exchange.TerminalBounds
public import FixedProof.Exchange.EnvelopeBounds

@[expose] public section

/-! Lemma 40 for the rectangular partner average of a nested test. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

private theorem norm_prefix_max {m N : ℕ} {I : Type*} (J : Finset I) (u v : I → ℤ)
    (a b : ℕ) (g : Orders m N → ℝ) (f : I → Orders m N → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (bounds : ∀ i ∈ J, 0 ≤ u i ∧ u i ≤ a ∧ 0 ≤ v i ∧ v i ≤ b)
    (hf : ∀ i ∈ J, ∀ w, |f i w| ≤ C * |ce (prefixH m N (u i) (v i)) g w|) :
    norm₂ (fun w => (insert 0 (J.image fun i => |f i w|)).sup' (by simp) id) ≤
      4 * C * norm₂ g := by
  refine (Real.sqrt_le_sqrt (prefix_rect_max J u v a b g f hC bounds hf)).trans_eq ?_
  rw [show 16 * C ^ 2 = (4 * C) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rfl

set_option maxHeartbeats 1200000 in
theorem lemma40 {r : ℕ} (hr : 3 ≤ r) :
    ∃ C > 0, ∀ {m N L : ℕ} {K E : ℤ} {h D : ℝ} {f : Test m N},
      let B := (r - 1) * L
      Geometry r m N L K E h → Nested B L f → 1 ≤ D →
      avg (fun w => |(cutoff B L K E f w : ℝ)| ^ 12) ≤ D ^ 12 →
      let F := partner r B L K E f
      √(avg fun w => (maxMoment B L K E 1 F w) ^ 2) ≤ C * D / m ∧
      √(avg fun w => (maxMoment B L K E 2 F w) ^ 2) ≤ C * D ^ 2 / m := by
  let c := layerConstant r
  let C₁ := 512 * (r : ℝ) ^ 2 * c
  let C₂ := 4096 * (r : ℝ) ^ 2 + 196608 * (r : ℝ) ^ 3 * c
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have c0 : 0 ≤ c := by dsimp [c, layerConstant]; positivity
  have c10 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have c20 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨1 + C₁ + C₂, by positivity, ?_⟩
  intro m N L K E h D f B geom nest hD mom F
  let J : Finset ℤ := Ioc (-(B : ℤ)) L
  let A := K + (L : ℤ)
  let C := E + (B : ℤ)
  let top := valueAt F A C
  let T := fun v => -((r : ℝ) - 1) * (cutoff B L K E f v : ℝ)
  let P := valueAt (partnerAverage B L K E (fun v => T v ^ 2)) A C
  let g₁ := fun w => |swapDir (inLabel m N) top w|
  let g₂ := fun w => (512 / (m : ℝ)) * P w + 8 * r * swapGam (inLabel m N) top w
  have mpos : 0 < m := (show 0 < 12 * r ^ 3 * L by have := geom.L_pos; positivity).trans_le geom.room
  have m0 : (0 : ℝ) < m := by exact_mod_cast mpos
  have n0 : (0 : ℝ) < N := by linarith [geom.outside_ge]
  have D0 : 0 < D := by linarith
  have sizes (a b : ℤ) (a₁ : K - B ≤ a) (a₂ : a ≤ A) (b₁ : E - L ≤ b) (b₂ : b ≤ C) :
      0 ≤ a ∧ 0 ≤ b ∧ 2 * a < m ∧ 2 * b < N := by
    obtain ⟨h1, h2, h3, h4⟩ := geom.rectangle_sizes a₁ a₂ b₁ b₂
    have a0 : 0 ≤ (a : ℝ) := by
      by_contra! ha
      linarith [h1, mul_neg_of_pos_of_neg (show 0 < 4 * (r : ℝ) by positivity) ha]
    have b0 : 0 ≤ (b : ℝ) := by
      by_contra! hb
      linarith [h3, mul_neg_of_pos_of_neg (show 0 < 4 * (r : ℝ) by positivity) hb]
    have a' : (2 : ℝ) * a < m := by linarith
    have b' : (2 : ℝ) * b < N := by linarith
    exact ⟨by exact_mod_cast a0, by exact_mod_cast b0, by exact_mod_cast a', by exact_mod_cast b'⟩
  obtain ⟨A0, C0, Aroom, Croom⟩ := sizes A C (by dsimp [A]; omega) le_rfl
    (by dsimp [C]; omega) le_rfl
  have bound j (hj : j ∈ J) : 0 ≤ K + j ∧ K + j ≤ A.toNat ∧
      0 ≤ E - j ∧ E - j ≤ C.toNat := by
    obtain ⟨hj1, hj2⟩ := mem_Ioc.1 hj
    have q1 : K + j ≤ A := by dsimp [A]; omega
    have q2 : E - j ≤ C := by dsimp [C]; omega
    have hh := sizes (K+j) (E-j) (by omega) q1 (by omega) q2
    exact ⟨hh.1, by omega, hh.2.1, by omega⟩
  obtain ⟨terminal₁, terminal₂⟩ := terminal_bounds geom nest hD mom
  have ng1 : norm₂ g₁ ≤ 32 * r * c * D / m := by
    simpa only [norm₂, g₁, sq_abs, c] using terminal₁
  have ngP : norm₂ P ≤ 2 * (r : ℝ) ^ 2 * D ^ 2 := by
    refine (partner_terminal_norm A0 C0 Aroom Croom _).trans ?_
    have point (v : Orders m N) : (T v ^ 2) ^ 2 ≤
        (r : ℝ) ^ 4 * (D ^ 4 + |(cutoff B L K E f v : ℝ)| ^ 12 / D ^ 8) := by
      let x := |(cutoff B L K E f v : ℝ)|
      have hx0 : 0 ≤ x := abs_nonneg _
      have bnd : x ^ 4 ≤ D ^ 4 + x ^ 12 / D ^ 8 := by
        rcases le_total x D with hh | hh
        · exact (pow_le_pow_left₀ hx0 hh 4).trans (le_add_of_nonneg_right (by positivity))
        · have d := pow_le_pow_left₀ D0.le hh 8
          have q : x ^ 4 ≤ x ^ 12 / D ^ 8 := by
            rw [le_div_iff₀ (by positivity)]
            calc _ ≤ x ^ 4 * x ^ 8 := mul_le_mul_of_nonneg_left d (by positivity)
                 _ = _ := by ring
          exact q.trans (le_add_of_nonneg_left (by positivity))
      have br : |(-((r : ℝ) - 1))| ≤ r := by
        rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ (r : ℝ) - 1)]
        linarith
      have fac := pow_le_pow_left₀ (abs_nonneg _) br 4
      have lhs : (T v ^ 2) ^ 2 = |-((r : ℝ) - 1)| ^ 4 * x ^ 4 := by
        change ((-((r : ℝ) - 1) * cutoff B L K E f v) ^ 2) ^ 2 = _
        dsimp [x]
        rw [show |(-((r : ℝ) - 1))| ^ 4 = (-((r : ℝ) - 1)) ^ 4 from
          by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul],
          show |(cutoff B L K E f v : ℝ)| ^ 4 = (cutoff B L K E f v : ℝ) ^ 4 from
          by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
        ring
      rw [lhs]
      exact mul_le_mul fac bnd (by positivity) (by positivity)
    have hm := EE_mono point
    rw [EE_mul, EE_add, EE_const] at hm
    have hcut : (EE fun v => |(cutoff B L K E f v : ℝ)| ^ 12 / D ^ 8) ≤ D ^ 4 := by
      simp only [div_eq_mul_inv, ← expect_mul, EE]
      have hl : (EE fun v => |(cutoff B L K E f v : ℝ)| ^ 12) * (D ^ 8)⁻¹ ≤
          D ^ 12 * (D ^ 8)⁻¹ := mul_le_mul_of_nonneg_right mom (by positivity)
      exact hl.trans_eq (by field_simp)
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_left hcut (show 0 ≤ (r : ℝ)^4 by positivity)])
  have ng2 : norm₂ g₂ ≤ (1024 * (r : ℝ) ^ 2 + 49152 * (r : ℝ) ^ 3 * c) * D ^ 2 / m := by
    unfold g₂
    refine (norm₂_add _ _).trans ?_
    rw [norm₂_scale, norm₂_scale, abs_of_nonneg (by positivity : 0 ≤ 512 / (m : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ 8 * (r : ℝ))]
    refine (add_le_add (mul_le_mul_of_nonneg_left ngP (by positivity))
      (mul_le_mul_of_nonneg_left terminal₂ (by positivity))).trans_eq ?_
    dsimp [top, c, P]
    ring
  have h1 := norm_prefix_max J (fun j => K + j) (fun j => E - j) A.toNat C.toNat
    g₁ (fun j => moment K E j 1 F) (C := 4 * r) (by positivity) bound
    (fun j hj w => (moment_envelopes geom f hj w).1)
  have h2 := norm_prefix_max J (fun j => K + j) (fun j => E - j) A.toNat C.toNat
    g₂ (fun j => moment K E j 2 F) (C := 1) (by norm_num) bound
    (fun j hj w => by simpa only [one_mul] using (moment_envelopes geom f hj w).2)
  constructor
  · change norm₂ (maxMoment B L K E 1 F) ≤ _
    refine h1.trans ((mul_le_mul_of_nonneg_left ng1 (by positivity)).trans ?_)
    have en : 4 * (4 * (r : ℝ)) * (32 * r * c * D / m) = C₁ * D / m := by dsimp [C₁]; ring
    rw [en]
    gcongr
    linarith
  · change norm₂ (maxMoment B L K E 2 F) ≤ _
    refine h2.trans ((mul_le_mul_of_nonneg_left ng2 (by positivity : 0 ≤ (4 : ℝ) * 1)).trans ?_)
    have en : 4 * 1 * ((1024 * (r : ℝ) ^ 2 + 49152 * (r : ℝ) ^ 3 * c) * D ^ 2 / m) =
        C₂ * D ^ 2 / m := by dsimp [C₂]; ring
    rw [en]
    gcongr
    linarith

end Exchange
