module

public import TT.CutoffTable

@[expose] public section

/-! Balancing two row masses and checking the current root degree. -/
namespace TT
open Cells
noncomputable section
variable {x y m b L : ℝ}

theorem halves (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hu : b ≤ 1) (h : x+y ≤ L) :
    x^b+y^b ≤ 2*(L/2)^b := by
  have he : (1/2:ℝ)*x+1/2*y ≤ L/2 := by linarith
  have hc := (Real.concaveOn_rpow hb hu).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  linarith only [hc,Real.rpow_le_rpow (by positivity) he hb]

theorem capped (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hu : b ≤ 1) (h : x+y ≤ L)
    (hm : x ≤ m) (hl : 2*m < L) : x^b+y^b ≤ m^b+(L-m)^b := by
  let t := (m-x)/(L-2*x)
  have hd : 0 < L-2*x := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm) hd.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have he : t*(L-2*x) = m-x := div_mul_cancel₀ _ hd.ne'
  have hs : 0 ≤ L-x := by linarith
  have f := (Real.concaveOn_rpow hb hu).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hs)
  have h1 := f ht' ht (by ring)
  have h2 := f ht ht' (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1-t)*x+t*(L-x) = m by linarith] at h1
  rw [show t*x+(1-t)*(L-x) = L-m by linarith] at h2
  linarith only [h1,h2,Real.rpow_le_rpow hy (show y ≤ L-x by linarith) hb]

theorem upRoot {d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y^d) :
    root d x ≤ y := by
  by_contra! he
  exact (pow_lt_pow_left₀ he hy hd.ne').not_ge ((root_pow hd hx).le.trans h)

theorem lowRoot {d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) (h : x^d ≤ y) :
    x ≤ root d y := by
  have hy := (pow_nonneg hx _).trans h
  by_contra! he
  exact (pow_lt_pow_left₀ he (Real.rpow_nonneg hy _) hd.ne').not_ge
    (h.trans (root_pow hd hy).ge)

theorem scalar {n d : ℕ} (hd : 0 < d) (k : ℕ) (hk : k ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ L) (a b c : ℝ)
    (hw : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ hi^k ≤ a^d ∧ L/2 ≤ b^d ∧
      c^d ≤ lo^3 ∧ a+2*b < 3*c) :
    root d (P^n)+(root d x+root d y) < 3*root d (P^3) := by
  obtain ⟨ha,hb,hc,h1,h2,h3,h4⟩ := hw
  have hl : 0 ≤ lo := by unfold lo; positivity
  have f := upRoot hd (pow_nonneg P_pos.le n) ha
    ((pow_le_pow_of_le_one P_pos.le P_lt_one.le hk).trans
      ((pow_le_pow_left₀ P_pos.le bracket.2 k).trans h1))
  have g := upRoot hd (show 0 ≤ L/2 by linarith) hb h2
  have r := lowRoot hd hc (h3.trans (pow_le_pow_left₀ hl bracket.1 3))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have t : root d x + root d y ≤ 2*root d (L/2) :=
    halves hx hy (by positivity) ((div_le_one (by positivity)).mpr hd') h
  linarith only [f,g,r,t,h4]

theorem seven_cap (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 7/8) (hm : x ≤ P^3) :
    root 4 (P^7)+(root 4 x+root 4 y) < 3*root 4 (P^3) := by
  have hp := P_pos
  have hl := pow_le_pow_left₀ (show 0 ≤ lo by unfold lo; positivity) bracket.1 3
  have hu : 2*P^3 < 7/8 := by
    have := pow_le_pow_left₀ hp.le bracket.2 3
    unfold hi at this; linarith
  have hh : root 4 x+root 4 y ≤ root 4 (P^3)+root 4 (7/8-P^3) :=
    capped hx hy (by norm_num) (by norm_num) hs hm hu
  have f : root 4 (P^7) ≤ 3606/10000 := upRoot (by decide) (by positivity) (by norm_num)
    ((pow_le_pow_left₀ hp.le bracket.2 7).trans (by norm_num [hi]))
  have g : root 4 (7/8-P^3) ≤ 9151/10000 := upRoot (by decide) (by linarith) (by norm_num)
    ((sub_le_sub_left hl _).trans (by norm_num [lo]))
  have r : 6458/10000 ≤ root 4 (P^3) := lowRoot (by decide) (by norm_num)
    (le_trans (by norm_num [lo]) hl)
  linarith only [f,g,r,hh]
end
end TT
