module

public import FW.Rounding

@[expose] public section

/-! Local bounds for a score leaf. All denominators are positive on the
certified domain. A row's tangent estimate uses the closest point to one. -/
namespace FW.Cells
noncomputable section
variable {B b : Exp} {n d l h : ℕ} {r : Row} {D X a u : ℝ}

theorem apply_grid (hb : 0 < B.b) (hu : B.real ≤ 1) (hg : grid B d r = true)
    (hl : 0 < r.xl) (hx : val r.xl ≤ X) (ha : 0 ≤ a) (ha' : a ≤ 1-P)
    (hd : D ≤ val d) (he : D ≤ X*(A P B.real a-T P B.real a))
    (hr : A P B.real a-T P B.real a ≤ val (r.A-r.T)) :
    val (phi r)*D ≤ X*(A P B.real a-1) := by
  obtain ⟨hs,hR,hU,hH⟩ := grid_round hb hg
  simp only [grid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨_,hc⟩,h1⟩,h2⟩ := hg
  have hh := phi_bound h1 h2 hR hU
  have hX := (val_nn _).trans hx
  apply grid_gain P_pos P_lt_one (by unfold Exp.real; positivity) hu (val_nn _) hs ha ha'
    hX (val_nn _) hh.1 hh.2 he
  rcases hc with hz|hc
  · exact .inl (by simp [val,point,hz])
  right
  have hg' := val_mono hc
  rw [val_add] at hg'
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show val (min (r.A-r.T) (up (S*d) r.xl)) ≤ A P B.real (val (point r)) -
      T P B.real (val (point r)) by linarith only [hg',hR,hH]) hX)
  rcases le_total (r.A-r.T) (up (S*d) r.xl) with h|h
  · rw [min_eq_left h]
    exact he.trans (mul_le_mul_of_nonneg_left hr hX)
  rw [min_eq_right h,Nat.mul_comm S d]
  exact hd.trans ((div_le_iff₀' (val_pos hl)).mp (upper_div d hl) |>.trans
    (mul_le_mul_of_nonneg_right hx (val_nn _)))

def tangent (c u : ℝ) := u^c-1-c*(u-1)

theorem tangent_nn {c : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) : 0 ≤ tangent c u := by
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ u-1 by linarith) hc
  rw [show 1+(u-1) = u by ring] at h
  unfold tangent
  linarith

theorem tangent_toward {c v : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u)
    (hv : (u ≤ v ∧ v ≤ 1) ∨ (1 ≤ v ∧ v ≤ u)) : tangent c v ≤ tangent c u := by
  by_cases he : u = 1
  · rw [show v = u by rcases hv with h|h <;> linarith]
  let k := (v-1)/(u-1)
  have hk : 0 ≤ k ∧ k ≤ 1 := by
    rcases hv with h|h
    · have hd : u-1 < 0 := by grind
      exact ⟨div_nonneg_of_nonpos (by linarith) hd.le,(div_le_iff_of_neg hd).mpr (by linarith)⟩
    · have hd : 0 < u-1 := by grind
      exact ⟨div_nonneg (by linarith) hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩
  have e : k*u+(1-k) = v := by
    have h : k*(u-1) = v-1 := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    linarith
  have ht := (convexOn_rpow hc).2 (Set.mem_Ici.mpr hu)
    (Set.mem_Ici.mpr (show (0:ℝ) ≤ 1 by norm_num)) hk.1 (sub_nonneg.mpr hk.2) (by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one,e] at ht
  have h := mul_le_of_le_one_left (tangent_nn hc hu) hk.2
  unfold tangent at *
  linarith only [h,ht,congrArg (fun z => c*z) e]

def ratio (B b : Exp) := ((B.a*b.b:ℕ):ℝ)/((B.b*b.a:ℕ):ℝ)

theorem tangent_floor (hb : 0 < b.a) (hB : 0 < B.b) (hc : 1 ≤ ratio B b)
    (hl : val l ≤ u) (hh : u ≤ val h)
    (hf : val r.f ≤ (val (max l (min h S)))^(ratio B b)) :
    val (gain B b l h r) ≤ tangent (ratio B b) u := by
  let j := max l (min h S)
  have h0 := (val_nn _).trans hl
  have near : (u ≤ val j ∧ val j ≤ 1) ∨ (1 ≤ val j ∧ val j ≤ u) := by
    unfold j
    rcases le_total h S with h1|h1
    · rw [min_eq_left h1]
      have h2 : l ≤ h := by
        by_contra! he
        have hm : val h < val l := div_lt_div_of_pos_right (by exact_mod_cast he) S_pos
        linarith
      rw [max_eq_right h2]
      exact .inl ⟨hh,(val_mono h1).trans val_S.le⟩
    rw [min_eq_right h1]
    rcases le_total S l with h2|h2
    · rw [max_eq_left h2]
      exact .inr ⟨val_S.ge.trans (val_mono h2),hl⟩
    rw [max_eq_right h2,val_S]
    grind
  apply le_trans _ (tangent_toward hc h0 near)
  let m := B.a*b.b
  let t := B.b*b.a
  have ht : (0:ℝ) < t := by unfold t; positivity
  by_cases hs : S*t+j*m ≤ r.f*t+S*m
  · have hdiv := floor_mul (r.f*t+S*m-(S*t+j*m)) t
    rw [Nat.cast_sub hs] at hdiv
    change (gain B b l h r : ℝ)*t ≤ _ at hdiv
    simp only [Nat.cast_add,Nat.cast_mul] at hdiv
    unfold tangent
    apply le_trans _ (sub_le_sub (sub_le_sub hf le_rfl) le_rfl)
    change val (gain B b l h r) ≤ val r.f - 1 - (m:ℝ)/t*(val j-1)
    have hS := S_pos
    unfold val
    field_simp
    linarith only [hdiv]
  · have he : gain B b l h r = 0 := by
      change (r.f*t+S*m-(S*t+j*m))/t = 0
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs),Nat.zero_div]
    rw [he,show val 0 = 0 by simp [val]]
    exact tangent_nn hc (val_nn _)

end
end FW.Cells
