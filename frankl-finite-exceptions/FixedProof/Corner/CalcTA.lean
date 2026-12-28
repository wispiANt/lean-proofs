module

public import FixedProof.Corner.CalcRowB
public import FixedProof.Corner.CalcTDef

@[expose] public section

/-! Lemma 11 (e), part 1: the first moment `J = Σ (j - z) W_j (u_j - v_j)` of the difference of the two sections. -/
open Finset
namespace Corner
variable {r : ℕ} {K K₂ M C B : ℝ} {P : Dat r} {s : ℕ} {D z l : ℝ} {u v : ℕ → ℝ}

/-- `J = Σ (j - z) W_j (u_j - v_j)` -/
noncomputable def Dat.Jr (P : Dat r) (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), P.W s D j * (u j - v j) * (j - z)

theorem Qrow_eq (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : P.Qrow s D u z = P.Qu s D u z := rfl

/-- the mass of the row, exactly -/
theorem Rw.mass (R : Rw K K₂ M C P s D u v z l) :
    ∑ j ∈ range (s + 1), P.W s D j * ((1 - (D - j) / (P.n - s)) * u j + (D - j) / (P.n - s) * v j) =
      P.F s D z - (D - z) / ((P.n - s : ℕ) : ℝ) * (P.F s D z - P.F s D (z - l)) + P.Jr s D u v z / ((P.n - s : ℕ) : ℝ) := by
  have wf := R.pu.wf
  have N0 : 0 < ((P.n - s : ℕ) : ℝ) := by linarith [wf.N2, wf.sm.w0]
  rw [← wf.cN]
  set N := ((P.n - s : ℕ) : ℝ)
  rw [R.row.hz, R.row.hl, Dat.Jr, ← sum_sub_distrib, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  field_simp; ring

/-- first moments of sequences that vanish above the window: the ranks far below are negligible -/
theorem Rw.first (R : Rw K K₂ M C P s D u v z l) {a : ℕ → ℝ} (a0 : ∀ j, 0 ≤ a j) (a1 : ∀ j, a j ≤ 1)
    (at' : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → a j = 0) :
    |∑ j ∈ range (s + 1), P.W s D j * a j * (j - z)| ≤ 5 * (P.et * P.t) * ∑ j ∈ range (s + 1), P.W s D j * a j + 2 * P.w * P.ta s D z := by
  have wf := R.pu.wf
  have sm := wf.sm; have w0 := sm.w0; have et0 := wf.et0; have eb := wf.eb
  have hz := abs_le.1 R.row.rz
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := wf.kk R.pu.hz
  have low := wf.low R.pu.lo R.pu.hz
  have z0 := wf.zt (R.pu.hz.trans (by linarith))
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  set k := ⌈z⌉₊ with hk
  have ks : (k:ℝ) ≤ 2 * P.w := le_trans (by exact_mod_cast k3) wf.m3
  have nn : ∀ j : ℕ, 0 ≤ P.W s D j * a j := fun j => by
    by_cases h : P.x s + 2 * P.et * P.t < j
    · rw [at' j h, mul_zero]
    · exact mul_nonneg (wf.Wpos (Nat.cast_nonneg j) (by linarith)).le (a0 j)
  have key : ∀ j ∈ range (s + 1), |P.W s D j * a j * (j - z)| ≤ 5 * (P.et * P.t) * (P.W s D j * a j)
      + (if j < k - P.tt then 2 * P.w * P.W s D j else 0) := fun j _ => by
    have n := nn j
    rw [abs_mul, abs_of_nonneg n]
    split_ifs with h
    · have h1 : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have h2 : (j:ℝ) + P.tt ≤ k := by exact_mod_cast (by omega : j + P.tt ≤ k)
      have pj := (wf.Wpos (y := (j:ℝ)) (Nat.cast_nonneg j) (by linarith [(abs_le.1 k5).2])).le
      have a' : |(j:ℝ) - z| ≤ 2 * P.w := by
        rw [abs_le]; constructor <;> linarith [k1.1, k1.2, Nat.cast_nonneg (α := ℝ) j]
      have : P.W s D j * a j ≤ P.W s D j := mul_le_of_le_one_right pj (a1 j)
      calc _ ≤ P.W s D j * (2 * P.w) := mul_le_mul this a' (abs_nonneg _) pj
        _ ≤ _ := by have : 0 ≤ 5 * (P.et * P.t) * (P.W s D j * a j) := by positivity
                    linarith
    · by_cases h' : P.x s + 2 * P.et * P.t < j
      · rw [at' j h']; simp
      · have h2 : (k:ℝ) ≤ j + P.tt := by exact_mod_cast (by omega : k ≤ j + P.tt)
        have : |(j:ℝ) - z| ≤ 5 * (P.et * P.t) := by
          rw [abs_le]; constructor <;> linarith [k1.1, k1.2]
        rw [add_zero, mul_comm]; exact mul_le_mul_of_nonneg_right this n
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add le_rfl ?_
  rw [← sum_filter]
  have e : (range (s + 1)).filter (fun j => j < k - P.tt) = range (k - P.tt) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [e, ← mul_sum]
  gcongr

/-- `J` for small `l` -/
theorem Rw.J_l (R : Rw K K₂ M C P s D u v z l) (RB : RwB B P s D u v z l) (hM : 2 * M * P.h ≤ 1) (l2 : l ≤ 2) :
    0 ≤ P.F s D z - P.F s D (z - l) ∧ |P.F s D z - P.F s D (z - l) - l * P.W s D z| ≤ M * P.h * P.W s D z * l ∧
    |P.Jr s D u v z| ≤ 10 * (P.et * P.t) * (l * P.W s D z) + 2 * P.w * P.ta s D z := by
  have wf := R.pu.wf; have et0 := wf.et0
  have W0 := R.nb.pos
  have l0 := RB.l0
  have sl := R.nb.slope (y := z - l) (y' := z) (by rw [abs_le]; constructor <;> linarith) (by simp)
  rw [sub_sub_cancel, abs_of_nonneg l0] at sl
  have eq : P.F s D z - P.F s D (z - l) = ∑ j ∈ range (s + 1), P.W s D j * (u j - v j) := by
    rw [R.row.hz, R.row.hl, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have f := R.first (a := fun j => u j - v j) (fun j => by linarith [R.row.vu j])
    (fun j => by linarith [R.row.u1 j, R.row.u0 (j + 1), R.row.uv j]) (fun j hj => by show u j - v j = 0; rw [R.row.top j hj, R.top_v j hj, sub_zero])
  rw [← eq] at f
  have b := abs_le.1 sl
  have lW : 0 ≤ l * P.W s D z := by positivity
  have c : M * P.h * P.W s D z * l ≤ 1 / 2 * (l * P.W s D z) := by
    calc _ = M * P.h * (l * P.W s D z) := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨by linarith, sl, f.trans (add_le_add ?_ le_rfl)⟩
  calc _ ≤ 5 * (P.et * P.t) * (2 * (l * P.W s D z)) := by gcongr; linarith
    _ = _ := by ring

/-- the exact formula for `J` by summation by parts -/
theorem Rw.J_eq (R : Rw K K₂ M C P s D u v z l) :
    P.Jr s D u v z = (∑ j ∈ range (s + 1), P.W s D j * u j * ((j - z) - P.rq s D j * (j - 1 - z))
        - lat P.t (fun y => P.W s D y * ((y - z) - P.rq s D y * (y - 1 - z))) z)
      - P.Ee s D u v (fun y => y - z) + (P.t + 1 : ℕ) * P.W s D (z - (P.t + 1 : ℕ)) := by
  have wf := R.pu.wf; have et0 := wf.et0
  have hz6 : |z - P.x s| ≤ 6 * P.et * P.t := R.pu.hz.trans (by linarith)
  have sec := wf.secV (u := u) (v := v) R.row.top hz6 (fun y => y - z)
  have e1 : P.Jr s D u v z = ∑ j ∈ range (s + 1), P.W s D j * u j * (j - z) - ∑ j ∈ range (s + 1), P.W s D j * v j * (j - z) := by
    rw [Dat.Jr, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j ∈ range (s + 1), P.W s D j * u j * ((j - z) - P.rq s D j * (j - 1 - z))
      = ∑ j ∈ range (s + 1), P.W s D j * u j * (j - z) - ∑ j ∈ range (s + 1), P.W s D j * u j * (P.rq s D j * (j - 1 - z)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have e3 : lat P.t (fun y => P.W s D y * ((y - z) - P.rq s D y * (y - 1 - z))) z
      = lat P.t (fun y => P.W s D y * (y - z)) z - lat P.t (fun y => P.W s D y * (P.rq s D y * (y - 1 - z))) z := by
    rw [lat, lat, lat, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have e4 : lat P.t (fun y => P.W s D y * (y - z)) z - lat P.t (fun y => P.W s D y * (y - z)) (z - 1)
      = (P.t + 1 : ℕ) * P.W s D (z - (P.t + 1 : ℕ)) := by
    have h := Finset.sum_range_sub (fun l : ℕ => P.W s D (z - l) * (z - l - z)) (P.t + 1)
    rw [lat, lat, ← sum_sub_distrib]
    have : ∀ l ∈ range (P.t + 1), P.W s D (z - l) * (z - l - z) - P.W s D (z - 1 - l) * (z - 1 - l - z)
        = -(P.W s D (z - (l + 1 : ℕ)) * (z - (l + 1 : ℕ) - z) - P.W s D (z - l) * (z - l - z)) := fun l _ => by
      have e : z - 1 - l = z - (l + 1 : ℕ) := by push_cast; ring
      rw [e]; ring
    rw [sum_congr rfl this, sum_neg_distrib, h]
    simp only [Nat.cast_zero, sub_zero, sub_self, mul_zero]; ring
  rw [e1, e2, e3]
  linarith

/-- the tail of the lattice is negligible -/
theorem WF.tail_W (wf : WF K P s D) (hz : |z - P.x s| ≤ 6 * P.et * P.t) :
    0 < P.W s D (z - (P.t + 1 : ℕ)) ∧ P.W s D (z - (P.t + 1 : ℕ)) ≤ P.ta s D z := by
  have S := wf.S
  have mz := wf.mem z hz
  have m1 := S.mem_l mz (le_refl (P.t + 1)); have m0 := S.mem_z mz
  have p1 := S.pos _ m1; have p0 := S.pos _ m0
  have w1 := wf.sm.w1; have w0 := wf.sm.w0
  have lo := S.log_lo m1 m0 (by linarith [Nat.cast_nonneg (α := ℝ) (P.t + 1)])
  have e : z - (z - ((P.t + 1 : ℕ):ℝ)) = P.t + 1 := by push_cast; ring
  rw [e] at lo
  refine ⟨p1, ?_⟩
  have h1 : P.W s D (z - (P.t + 1 : ℕ)) ≤ P.W s D z * Real.exp (-(P.h / K * (P.t + 1))) := by
    rw [← Real.log_le_log_iff p1 (by positivity), Real.log_mul p0.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
  refine h1.trans ?_
  rw [Dat.ta, mul_comm]
  gcongr
  refine S.tail.trans ?_
  rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 (by norm_num))
end Corner
