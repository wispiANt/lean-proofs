module

public import FixedProof.Corner.CalcRq
public import FixedProof.Corner.CalcRec
public import FixedProof.Corner.CalcPro

@[expose] public section

/-! One row: exact identities between the two sections. -/
open Finset
namespace Corner
variable {r : ℕ} {K : ℝ} {P : Dat r} {s : ℕ} {D z : ℝ}

theorem WF.mono_low (wf : WF K P s D) {y y' : ℝ} (h0 : 0 ≤ y) (hy : y ≤ y') (h : y' ≤ z) (hz : |z - P.x s| ≤ 6 * P.et * P.t) :
    P.W s D y ≤ P.W s D y' := by
  have pp : ∀ u ∈ Set.Icc 0 z, Pp s (P.n - s : ℕ) D u := fun u hu => wf.pp hu.1 hu.2 hz
  have sm := wf.sm
  have lo := wf.S.lo _ (wf.S.mem_z (wf.mem z hz))
  have : 0 < P.h / K := div_pos sm.h0 (by linarith [sm.K0])
  have sub : ∀ u ∈ Set.Icc y y', u ∈ Set.Icc 0 z := fun u hu => ⟨h0.trans hu.1, hu.2.trans h⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc y y') (f := P.W s D) (fun u hu => (dWgb (pp u (sub u hu))).2.continuousAt.continuousWithinAt)
    (fun u hu => (dWgb (pp u (sub u (interior_subset hu)))).2.differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    (Set.left_mem_Icc.2 hy) (Set.right_mem_Icc.2 hy) hy
  have hu := sub u (interior_subset hu)
  have d := dWgb (pp u hu)
  have e : deriv (P.W s D) u = f0 s (P.n - s : ℕ) D u * (gb s u * gb (P.n - s) (D - u)) := d.2.deriv
  rw [e]
  have := f0_anti (M := s) (N := P.n - s) (D := D) hu.2 (fun w hw => pp w ⟨hu.1.trans hw.1, hw.2⟩)
  exact mul_nonneg (by linarith) d.1.le

theorem WF.xs (wf : WF K P s D) : P.x s + 2 * P.et * P.t < (s + 1 : ℕ) := by
  have e0 := wf.et0
  have h : |P.x s + 2 * P.et * P.t - P.x s| ≤ 3 * P.et * P.t := by rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]; linarith
  have k := (wf.kk h).2.2.1
  have a := Nat.le_ceil (P.x s + 2 * P.et * P.t)
  have : (⌈P.x s + 2 * P.et * P.t⌉₊ : ℝ) ≤ s := by exact_mod_cast k
  push_cast; linarith

theorem WF.xz (wf : WF K P s D) : 0 ≤ P.x s := by
  have e0 := wf.et0
  have := wf.zt (z := P.x s) (by rw [sub_self, abs_zero]; linarith)
  exact (Nat.cast_nonneg _).trans this.le

/-- the discrepancy `Σ W_j (v_j - u_{j+1}) f_j` -/
noncomputable def Dat.Ee (P : Dat r) (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), P.W s D j * (v j - u (j + 1)) * f j

theorem WF.shiftU (wf : WF K P s D) {u : ℕ → ℝ} (top : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → u j = 0) (f : ℝ → ℝ) :
    ∑ j ∈ range (s + 1), P.W s D j * u j * (P.rq s D j * f (j - 1)) = ∑ j ∈ range (s + 1), P.W s D j * u (j + 1) * f j := by
  have e0 := wf.et0
  have e : ∀ j ∈ range (s + 1), P.W s D j * u j * (P.rq s D j * f (j - 1)) = P.W s D (j - 1) * u j * f (j - 1) := fun j _ => by
    by_cases h : P.x s + 2 * P.et * P.t < j
    · rw [top j h]; ring
    · have := (wf.Wpos (Nat.cast_nonneg j) (by linarith)).ne'
      rw [Dat.rq]; field_simp
  rw [sum_congr rfl e, sum_range_succ', sum_range_succ, top (s + 1) (by have := wf.xs; exact_mod_cast this)]
  have h0 : P.W s D ((0:ℕ) - 1) = 0 := by rw [Dat.W]; simp [gb_neg_one]
  rw [h0]; simp

theorem WF.shiftL (wf : WF K P s D) (hz : |z - P.x s| ≤ 6 * P.et * P.t) (f : ℝ → ℝ) :
    lat P.t (fun y => P.W s D y * (P.rq s D y * f (y - 1))) z = lat P.t (fun y => P.W s D y * f y) (z - 1) := by
  refine sum_congr rfl fun l hl => ?_
  have := (wf.S.pos _ (wf.S.mem_l (wf.mem z hz) (Nat.le_of_lt (mem_range.1 hl)))).ne'
  have e : z - 1 - l = z - l - 1 := by ring
  show P.W s D (z - l) * (P.W s D (z - l - 1) / P.W s D (z - l) * f (z - l - 1)) = P.W s D (z - 1 - l) * f (z - 1 - l)
  rw [e]; field_simp

/-- **the exact identity for the second section** -/
theorem WF.secV (wf : WF K P s D) {u v : ℕ → ℝ} (top : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → u j = 0) (hz : |z - P.x s| ≤ 6 * P.et * P.t) (f : ℝ → ℝ) :
    ∑ j ∈ range (s + 1), P.W s D j * v j * f j - lat P.t (fun y => P.W s D y * f y) (z - 1) =
      (∑ j ∈ range (s + 1), P.W s D j * u j * (P.rq s D j * f (j - 1)) - lat P.t (fun y => P.W s D y * (P.rq s D y * f (y - 1))) z)
        + P.Ee s D u v f := by
  rw [wf.shiftU top f, wf.shiftL hz f, Dat.Ee]
  have : ∑ j ∈ range (s + 1), P.W s D j * v j * f j = ∑ j ∈ range (s + 1), P.W s D j * u (j + 1) * f j
      + ∑ j ∈ range (s + 1), P.W s D j * (v j - u (j + 1)) * f j := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this]; ring

/-- the quotient at integers -/
theorem WF.rq_int (wf : WF K P s D) (hz : |z - P.x s| ≤ 6 * P.et * P.t) {j : ℕ} (hj : (j:ℝ) ≤ z) : 0 ≤ P.rq s D j ∧ P.rq s D j ≤ 1 := by
  have hz' := (abs_le.1 hz).2
  have p := wf.Wpos (Nat.cast_nonneg j) (by linarith)
  rcases Nat.eq_zero_or_pos j with h | h
  · have h0 : P.W s D ((j:ℝ) - 1) = 0 := by rw [h, Dat.W]; simp [gb_neg_one]
    rw [Dat.rq, h0, zero_div]; exact ⟨le_rfl, zero_le_one⟩
  · have h1 : (1:ℝ) ≤ j := by exact_mod_cast h
    have p1 := wf.Wpos (y := (j:ℝ) - 1) (by linarith) (by linarith)
    exact ⟨(div_pos p1 p).le, (div_le_one p).2 (wf.mono_low (by linarith) (by linarith) hj hz)⟩

/-- the linear part of a comparison -/
theorem lin_part {t : ℕ} {W g : ℝ → ℝ} {u : ℕ → ℝ} {n : ℕ} (a : ℝ) :
    (∑ j ∈ range n, W j * u j * g j - lat t (fun y => W y * g y) z) = (∑ j ∈ range n, W j * u j * (g j - a * j) - lat t (fun y => W y * (g y - a * y)) z)
      + a * (∑ j ∈ range n, W j * u j * j - lat t (fun y => W y * y) z) := by
  have e1 : ∑ j ∈ range n, W j * u j * (g j - a * j) = ∑ j ∈ range n, W j * u j * g j - a * ∑ j ∈ range n, W j * u j * j := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have e2 : lat t (fun y => W y * (g y - a * y)) z = lat t (fun y => W y * g y) z - a * lat t (fun y => W y * y) z := by
    rw [lat, lat, lat, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

/-- what `pro_cmp` gives -/
structure Cmp {r : ℕ} (K₂ : ℝ) (P : Dat r) (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : Prop where
  c1 : ∀ (g g1 g2 : ℝ → ℝ) (δ₀ ρ δ₂ δ θ : ℝ), 0 ≤ δ₀ → 0 ≤ ρ → 0 ≤ δ₂ → δ₀ + ρ / P.h ≤ δ → δ₂ ≤ δ * P.h →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), HasDerivAt g (g1 y) y) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), HasDerivAt g1 (g2 y) y) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ≤ ⌈z⌉₊ → |g1 y| ≤ δ₀ + ρ * (⌈z⌉₊ - y)) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), P.x s - 6 * P.et * P.t ≤ y → |g1 y| ≤ δ) →
      (∀ y ∈ Set.Ioo (P.x s - 3 * P.t + 2) (P.x s + 5 * P.et * P.t), y ≤ ⌈z⌉₊ → |g2 y| ≤ δ₂) →
      ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j * |g j - g ⌈z⌉₊| ≤ θ →
      |∑ j ∈ range (s + 1), P.W s D j * u j * g j - lat P.t (fun y => P.W s D y * g y) z| ≤ K₂ * δ * (P.Qu s D u z + 2 * P.w * P.ta s D z) + θ
  c2 : (z - (⌈z⌉₊ - 1)) * (⌈z⌉₊ - z) * P.W s D ⌈z⌉₊ / 100 ≤ P.Qu s D u z + 2 * P.w * P.ta s D z
  c3 : P.W s D (⌈z⌉₊ - 1 : ℕ) * (1 - u (⌈z⌉₊ - 1)) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z
  c4 : P.W s D ⌈z⌉₊ * (1 - u ⌈z⌉₊) ≤ P.Qu s D u z + 4 * P.w * P.ta s D z + 6 * (⌈z⌉₊ - z) * P.W s D ⌈z⌉₊

/-- the terms below the visible lattice for a function with bounded differences -/
theorem Pro.lowg {K₂ : ℝ} {u : ℕ → ℝ} (H : Pro K K₂ P s D u z) {g : ℕ → ℝ} {a b : ℝ} (hb : ∀ j : ℕ, j + P.tt + 1 ≤ ⌈z⌉₊ → |g j - b| ≤ a) (ha : 0 ≤ a) :
    ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j * |g j - b| ≤ a * P.ta s D z := by
  have wf := H.wf
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wf.kk H.hz
  have e0 := wf.et0
  calc _ ≤ ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j * a := sum_le_sum fun j hj => by
        have h := mem_range.1 hj
        have h1 : (j:ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast (by omega : j ≤ ⌈z⌉₊)
        have := (abs_le.1 a5).2
        exact mul_le_mul_of_nonneg_left (hb j (by omega)) (wf.Wpos (Nat.cast_nonneg j) (by linarith)).le
    _ = a * ∑ j ∈ range (⌈z⌉₊ - P.tt), P.W s D j := by rw [← sum_mul]; ring
    _ ≤ _ := by gcongr; exact wf.low H.lo H.hz
end Corner
