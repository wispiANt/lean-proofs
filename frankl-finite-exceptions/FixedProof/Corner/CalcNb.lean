module

import Mathlib.Analysis.Convex.Deriv
public import FixedProof.Corner.CalcTwoB
public import FixedProof.Corner.CalcKl

@[expose] public section

/-! The lattice sums near one rank: values, slopes and second derivatives. -/
open Finset
namespace Corner

/-- `f 0 = f 1 = 0` and `|f''| ≤ M` give `|f x| ≤ M x (1 - x)` -/
theorem two_zeros {f f1 f2 : ℝ → ℝ} {M : ℝ} (h1 : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f1 x) x) (h2 : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt f1 (f2 x) x)
    (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |f2 x| ≤ M) (f0 : f 0 = 0) (f1' : f 1 = 0) : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ M * (x * (1 - x)) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have key : ∀ (g g1 g2 : ℝ → ℝ), (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g1 x) x) → (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g1 (g2 x) x) →
      (∀ x ∈ Set.Icc (0:ℝ) 1, |g2 x| ≤ M) → g 0 = 0 → g 1 = 0 → ∀ x ∈ Set.Icc (0:ℝ) 1, g x ≤ M * (x * (1 - x)) := by
    intro g g1 g2 a1 a2 a3 a4 a5 x hx
    have cv : ConvexOn ℝ (Set.Icc 0 1) (fun x => g x + M * x ^ 2) := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (f' := fun x => g1 x + M * (2 * x)) (f'' := fun x => g2 x + M * 2)
        (fun x hx => ((a1 x hx).continuousAt.add (by fun_prop)).continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · refine HasDerivAt.hasDerivWithinAt (((a1 x (interior_subset hx)).fun_add ((hasDerivAt_pow 2 x).const_mul M)).congr_deriv ?_)
        norm_num
      · refine HasDerivAt.hasDerivWithinAt (((a2 x (interior_subset hx)).fun_add (((hasDerivAt_id x).const_mul 2).const_mul M)).congr_deriv ?_)
        norm_num
      · have := (abs_le.1 (a3 x (interior_subset hx))).1; linarith
    have := cv.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
    rw [a4, a5] at this
    nlinarith
  intro x hx
  rw [abs_le]
  refine ⟨?_, key f f1 f2 h1 h2 hM f0 f1' x hx⟩
  have := key (fun x => -f x) (fun x => -f1 x) (fun x => -f2 x) (fun x hx => (h1 x hx).fun_neg) (fun x hx => (h2 x hx).fun_neg)
    (fun x hx => by rw [abs_neg]; exact hM x hx) (by simp [f0]) (by simp [f1']) x hx
  linarith

namespace Sys
variable {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3)
include S

theorem pf_mul {y : ℝ} (hy : y ∈ Set.Ioo (A + t + 1) B) : pf t W Φ y * W y = ∑ l ∈ range (t + 1), Φ (y - l) * W (y - l) := by
  rw [pf, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have := (S.pos _ (S.mem_z hy)).ne'
  rw [om]; field_simp

/-- the second derivative of the lattice sum in two forms -/
theorem ddF {y : ℝ} (hy : y ∈ Set.Ioo (A + t + 1) B) :
    ∑ l ∈ range (t + 1), (Φ1 (y - l) + Φ (y - l) ^ 2) * W (y - l) = (pf1 t W Φ Φ1 y + pf t W Φ y * Φ y) * W y := by
  have a : HasDerivAt (fun y => pf t W Φ y * W y) ((pf1 t W Φ Φ1 y + pf t W Φ y * Φ y) * W y) y :=
    ((S.dpf hy).fun_mul (S.dW _ (S.mem_z hy))).congr_deriv (by ring)
  have b : HasDerivAt (fun y => ∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) (∑ l ∈ range (t + 1), (Φ1 (y - l) + Φ (y - l) ^ 2) * W (y - l)) y :=
    HasDerivAt.fun_sum fun l hl => by
      have m := S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))
      exact (Sys.shift l ((S.d1 _ m).fun_mul (S.dW _ m))).congr_deriv (by ring)
  have e : (fun y => pf t W Φ y * W y) =ᶠ[nhds y] fun y => ∑ l ∈ range (t + 1), Φ (y - l) * W (y - l) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun u hu => S.pf_mul hu
  exact b.unique (a.congr_of_eventuallyEq e.symm)
end Sys

section
variable {r : ℕ} (P : Dat r) (m : ℕ) (D : ℝ)
/-- the paper's `b y = (D - y) / N` -/
noncomputable def Dat.bb (y : ℝ) : ℝ := (D - y) / ((P.n - m : ℕ) : ℝ)
noncomputable def Dat.F1 (y : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), f0 m (P.n - m : ℕ) D (y - l) * P.W m D (y - l)
noncomputable def Dat.F2 (y : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), (f1 m (P.n - m : ℕ) D (y - l) + f0 m (P.n - m : ℕ) D (y - l) ^ 2) * P.W m D (y - l)
/-- the lattice sum of `W b` and its derivatives -/
noncomputable def Dat.Lb (y : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), P.W m D (y - l) * P.bb m D (y - l)
noncomputable def Dat.L1 (y : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), (f0 m (P.n - m : ℕ) D (y - l) * P.W m D (y - l) * P.bb m D (y - l)
  - P.W m D (y - l) * (1 / ((P.n - m : ℕ) : ℝ)))
noncomputable def Dat.L2 (y : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), ((f1 m (P.n - m : ℕ) D (y - l) + f0 m (P.n - m : ℕ) D (y - l) ^ 2) * P.W m D (y - l) * P.bb m D (y - l)
  - 2 * (f0 m (P.n - m : ℕ) D (y - l) * P.W m D (y - l)) * (1 / ((P.n - m : ℕ) : ℝ)))
/-- `λ = 2h/v` -/
noncomputable def Dat.lm {r : ℕ} (P : Dat r) : ℝ := 2 * P.h / P.v
end

structure Nb {r : ℕ} (M : ℝ) (P : Dat r) (m : ℕ) (D z : ℝ) : Prop where
  pos : 0 < P.W m D z
  W3 : ∀ y, |y - z| ≤ 3 → |P.W m D y - P.W m D z| ≤ M * P.h * P.W m D z
  dF : ∀ y, |y - z| ≤ 3 → HasDerivAt (P.F m D) (P.F1 m D y) y ∧ HasDerivAt (P.F1 m D) (P.F2 m D y) y ∧
    HasDerivAt (P.Lb m D) (P.L1 m D y) y ∧ HasDerivAt (P.L1 m D) (P.L2 m D y) y
  bF1 : ∀ y, |y - z| ≤ 3 → |P.F1 m D y - P.W m D z| ≤ M * P.h * P.W m D z
  bF2 : ∀ y, |y - z| ≤ 3 → |P.F2 m D y - P.lm * P.W m D z| ≤ M * (P.et * P.h) * P.W m D z
  bL2 : ∀ y, |y - z| ≤ 3 → |P.L2 m D y - 1 / r * P.lm * P.W m D z| ≤ M * (P.et * P.h) * P.W m D z

theorem WF.lmb {r : ℕ} {K : ℝ} {P : Dat r} {m : ℕ} {D : ℝ} (wf : WF K P m D) : 0 < P.lm ∧ P.lm ≤ K * P.h := by
  have sm := wf.sm; have h0 := sm.h0; have r3 := sm.r3
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  have v0 : 0 < P.v := by rw [Dat.v]; exact mul_pos q0 (by linarith)
  have v2 : 1 / P.v ≤ 2 * r := by
    have : 1 / 2 ≤ 1 - 1 / (r:ℝ) := by linarith
    calc 1 / (1 / (r:ℝ) * (1 - 1 / r)) ≤ 1 / (1 / (r:ℝ) * (1 / 2)) := by gcongr
      _ = _ := by field_simp
  refine ⟨div_pos (by positivity) v0, ?_⟩
  have kr := wf.kr
  rw [Dat.lm, div_eq_mul_one_div]
  calc 2 * P.h * (1 / P.v) ≤ 2 * P.h * (2 * r) := by gcongr
    _ = 4 * r * P.h := by ring
    _ ≤ _ := by gcongr; linarith

theorem WF.dfs {r : ℕ} {K : ℝ} {P : Dat r} {m : ℕ} {D : ℝ} (wf : WF K P m D) {y : ℝ} (my : y ∈ Set.Ioo (P.x m - 3 * P.t + P.t + 1) (P.x m + P.t / (16 * r))) :
    HasDerivAt (P.F m D) (P.F1 m D y) y ∧ HasDerivAt (P.F1 m D) (P.F2 m D y) y ∧
    HasDerivAt (P.Lb m D) (P.L1 m D y) y ∧ HasDerivAt (P.L1 m D) (P.L2 m D y) y := by
  have S := wf.S
  have db : ∀ u, HasDerivAt (P.bb m D) (-(1 / ((P.n - m : ℕ) : ℝ))) u := fun u => by
    refine (((hasDerivAt_id u).const_sub D).div_const _).congr_deriv ?_; ring
  have hm : ∀ l ∈ range (P.t + 1), y - l ∈ Set.Ioo (P.x m - 3 * P.t) (P.x m + P.t / (16 * r)) := fun l hl => S.mem_l my (Nat.le_of_lt (mem_range.1 hl))
  refine ⟨HasDerivAt.fun_sum fun l hl => ?_, HasDerivAt.fun_sum fun l hl => ?_, HasDerivAt.fun_sum fun l hl => ?_, HasDerivAt.fun_sum fun l hl => ?_⟩
  · exact Sys.shift l (S.dW _ (hm l hl))
  · have a := (S.d1 _ (hm l hl)).fun_mul (S.dW _ (hm l hl))
    exact (Sys.shift l a).congr_deriv (by ring)
  · have a := (S.dW _ (hm l hl)).fun_mul (db (y - l))
    exact (Sys.shift l a).congr_deriv (by ring)
  · have a := (((S.d1 _ (hm l hl)).fun_mul (S.dW _ (hm l hl))).fun_mul (db (y - l))).fun_sub ((S.dW _ (hm l hl)).mul_const (1 / ((P.n - m : ℕ) : ℝ)))
    exact (Sys.shift l a).congr_deriv (by ring)

set_option maxHeartbeats 1000000 in
theorem nb_all (K : ℝ) (hK : 1 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (r : ℕ) (P : Dat r) (m : ℕ) (D z : ℝ), WF K P m D → M * P.et ≤ 1 →
    |z - P.x m| ≤ 5 * P.et * P.t → Nb M P m D z := by
  obtain ⟨K1, h1, H1⟩ := Sys.pf_bounds K hK
  obtain ⟨M1, m1, H2⟩ := moments K hK
  have K0 : 0 < K := by linarith
  have K10 : 0 < K1 := by linarith
  have M10 : 0 < M1 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (2 * K + 2 * K1 + K1 * K) + 6 * K * K := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨6 * K + 2 * K1 + 2 * Q + 2 * K + 4 * (M1 * (2 * K ^ 2)) + 16, by
    have : 0 < M1 * (2 * K ^ 2) := by positivity
    linarith, fun r P m D z wf hMe hz => ?_⟩
  have sm := wf.sm; have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0
  have K1h : K1 * P.h ≤ 1 := by
    refine le_trans ?_ hMe
    have : 0 < M1 * (2 * K ^ 2) := by positivity
    exact mul_le_mul (by linarith) sm.he h0.le (by linarith)
  have S := wf.S
  have eb := wf.eb
  have mem : ∀ y, |y - z| ≤ 3 → |y - P.x m| ≤ 6 * P.et * P.t := fun y hy => by
    have e : y - P.x m = (y - z) + (z - P.x m) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have mm : ∀ y, |y - z| ≤ 3 → y ∈ Set.Ioo (P.x m - 3 * P.t + P.t + 1) (P.x m + P.t / (16 * r)) := fun y hy => wf.mem y (mem y hy)
  have z3 : |z - z| ≤ 3 := by rw [sub_self, abs_zero]; norm_num
  have W0 : 0 < P.W m D z := S.pos _ (S.mem_z (mm z z3))
  have Kh4 : 4 * K * P.h ≤ 1 := wf.small
  have eh0 : 0 < P.et * P.h := by positivity
  have hh : P.h * P.h ≤ P.et * P.h := by gcongr; exact sm.he
  have fb : ∀ u ∈ Set.Ioo (P.x m - 3 * P.t) (P.x m + P.t / (16 * r)), |f0 m (P.n - m : ℕ) D u| ≤ K * P.h := fun u hu => by
    have l := S.lo u hu; have : 0 < P.h / K := by positivity
    rw [abs_of_pos (by linarith)]; exact S.hi u hu
  have W3 : ∀ y, |y - z| ≤ 3 → |P.W m D y - P.W m D z| ≤ 6 * K * P.h * P.W m D z := fun y hy => by
    have my := S.mem_z (mm y hy); have mz := S.mem_z (mm z z3)
    have pos := S.pos _ my
    have d : |Real.log (P.W m D y) - Real.log (P.W m D z)| ≤ K * P.h * 3 := by
      rcases le_total y z with h | h
      · have := S.mvt (f := fun u => Real.log (P.W m D u)) (fun u hu => S.dlog hu) my mz (fun u hu => fb u ⟨my.1.trans_le hu.1, hu.2.trans_lt mz.2⟩) h
        rw [abs_sub_comm]; refine this.trans ?_
        gcongr; have := (abs_le.1 hy).1; linarith
      · have := S.mvt (f := fun u => Real.log (P.W m D u)) (fun u hu => S.dlog hu) mz my (fun u hu => fb u ⟨mz.1.trans_le hu.1, hu.2.trans_lt my.2⟩) h
        refine this.trans ?_
        gcongr; have := (abs_le.1 hy).2; linarith
    have e : P.W m D y - P.W m D z = (Real.exp (Real.log (P.W m D y) - Real.log (P.W m D z)) - 1) * P.W m D z := by
      rw [Real.exp_sub, Real.exp_log pos, Real.exp_log W0]; field_simp
    rw [e, abs_mul, abs_of_pos W0]
    gcongr
    refine (exp_sub_one_le (d.trans (by linarith))).trans ?_
    linarith
  have lam := wf.lmb
  have N2 := wf.N2
  have N0 : 0 < ((P.n - m : ℕ) : ℝ) := by linarith
  have iN : 1 / ((P.n - m : ℕ) : ℝ) ≤ 2 * (1 / P.w) := by
    calc 1 / ((P.n - m : ℕ) : ℝ) ≤ 1 / (P.w / 2) := one_div_le_one_div_of_le (by positivity) N2
      _ = _ := by field_simp
  have iN' : 1 / ((P.n - m : ℕ) : ℝ) ≤ 2 * (P.et * P.h ^ 2) := iN.trans (by have := sm.iw; linarith)
  have iN0 : 0 < 1 / ((P.n - m : ℕ) : ℝ) := by positivity
  have h1' := sm.h1
  have e2 := sm.e2
  have core : ∀ y, |y - z| ≤ 3 → |P.F1 m D y - P.W m D z| ≤ (6 * K + 2 * K1) * P.h * P.W m D z ∧
      |P.F2 m D y - P.lm * P.W m D z| ≤ Q * (P.et * P.h) * P.W m D z ∧
      |P.L2 m D y - 1 / r * P.lm * P.W m D z| ≤ (2 * Q + 2 * K + 4 * (M1 * (2 * K ^ 2)) + 16) * (P.et * P.h) * P.W m D z := fun y hy => by
    have my := mm y hy
    have w3 := W3 y hy
    have Wy := S.pos _ (S.mem_z my)
    have Wy2 : P.W m D y ≤ 2 * P.W m D z := by
      have := (abs_le.1 w3).2
      have h5 : 100 * K * P.h ≤ 1 := by
        have a := sm.Kh; have : (1:ℝ) / r ≤ 1 := by rw [div_le_one (by linarith [sm.r3])]; linarith [sm.r3]
        linarith
      have : 6 * K * P.h * P.W m D z ≤ 1 * P.W m D z := by gcongr; linarith
      linarith
    obtain ⟨p1, p2, -⟩ := H1 _ _ _ _ _ _ _ _ _ _ S Kh4 y my
    have f0b := fb y (S.mem_z my)
    have f1b := S.b1 y (S.mem_z my)
    have f0v := wf.v0 y (mem y hy)
    have f0v : |f0 m (P.n - m : ℕ) D y - P.lm| ≤ K * (P.et * P.h) := f0v
    have eF1 : P.F1 m D y = pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y * P.W m D y := (S.pf_mul my).symm
    have eF2 : P.F2 m D y = (pf1 P.t (P.W m D) (f0 m (P.n - m : ℕ) D) (f1 m (P.n - m : ℕ) D) y
      + pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y * f0 m (P.n - m : ℕ) D y) * P.W m D y := S.ddF my
    set p := pf P.t (P.W m D) (f0 m (P.n - m : ℕ) D) y
    set p' := pf1 P.t (P.W m D) (f0 m (P.n - m : ℕ) D) (f1 m (P.n - m : ℕ) D) y
    set Φ := f0 m (P.n - m : ℕ) D y with hΦ
    have b1 : |P.F1 m D y - P.W m D z| ≤ (6 * K + 2 * K1) * P.h * P.W m D z := by
      have e : P.F1 m D y - P.W m D z = (p - 1) * P.W m D y + (P.W m D y - P.W m D z) := by rw [eF1]; ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos Wy]
      calc _ ≤ K1 * P.h * (2 * P.W m D z) + 6 * K * P.h * P.W m D z := by gcongr
        _ = _ := by ring
    have p1' : |p'| ≤ (K + K1) * (P.et * P.h) := by
      have e : p' = (p' - f1 m (P.n - m : ℕ) D y / 2) + f1 m (P.n - m : ℕ) D y / 2 := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      have a : K1 * (er P.h P.w / P.w) ≤ K1 * (P.et * P.h) := by
        gcongr
        calc er P.h P.w / P.w ≤ 1 / P.w := by gcongr; exact wf.er1.trans wf.er2
          _ ≤ _ := sm.iw1
      have b : K / P.w ≤ K * (P.et * P.h) := by rw [div_eq_mul_one_div]; gcongr; exact sm.iw1
      have c : 0 ≤ K / P.w := by positivity
      linarith
    have b2 : |P.F2 m D y - P.lm * P.W m D z| ≤ Q * (P.et * P.h) * P.W m D z := by
      have e : P.F2 m D y - P.lm * P.W m D z = (p' + (p - 1) * Φ + (Φ - P.lm)) * P.W m D y + P.lm * (P.W m D y - P.W m D z) := by rw [eF2]; ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos Wy, abs_of_pos lam.1]
      have a : |p' + (p - 1) * Φ + (Φ - P.lm)| ≤ (K + 2 * K1 + K1 * K) * (P.et * P.h) + K * (P.et * P.h) - K1 * (P.et * P.h) := by
        refine (abs_add_le _ _).trans ?_
        have := (abs_add_le p' ((p - 1) * Φ))
        have x : |(p - 1) * Φ| ≤ K1 * K * (P.et * P.h) := by
          rw [abs_mul]
          calc _ ≤ K1 * P.h * (K * P.h) := by gcongr
            _ = K1 * K * (P.h * P.h) := by ring
            _ ≤ _ := by gcongr
        linarith
      have a' : |p' + (p - 1) * Φ + (Φ - P.lm)| ≤ (2 * K + 2 * K1 + K1 * K) * (P.et * P.h) := by
        have : 0 < K1 * (P.et * P.h) := by positivity
        linarith
      calc _ ≤ (2 * K + 2 * K1 + K1 * K) * (P.et * P.h) * (2 * P.W m D z) + K * P.h * (6 * K * P.h * P.W m D z) := by gcongr; exact lam.2
        _ = (2 * (2 * K + 2 * K1 + K1 * K) * (P.et * P.h) + 6 * K * K * (P.h * P.h)) * P.W m D z := by ring
        _ ≤ (2 * (2 * K + 2 * K1 + K1 * K) * (P.et * P.h) + 6 * K * K * (P.et * P.h)) * P.W m D z := by gcongr
        _ = _ := by rw [hQ]; ring
    refine ⟨b1, b2, ?_⟩
    have bv := (wf.va y (mem y hy)).2
    have bv : |P.bb m D y - (1 / r + P.h)| ≤ K * (P.et * P.h) := bv
    have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
    have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
    have bv' : |P.bb m D y - 1 / r| ≤ 2 * P.h := by
      have e : P.bb m D y - 1 / r = (P.bb m D y - (1 / r + P.h)) + P.h := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos h0]
      have : K * (P.et * P.h) ≤ P.h := by
        calc _ = K * P.et * P.h := by ring
          _ ≤ 1 * P.h := by gcongr; exact sm.Ke
          _ = _ := one_mul _
      linarith
    have b2' : |P.bb m D y| ≤ 1 := by have := abs_le.1 bv'; rw [abs_le]; constructor <;> linarith
    set iN₀ := 1 / ((P.n - m : ℕ) : ℝ) with hiN
    set X : ℕ → ℝ := fun l => l * (f1 m (P.n - m : ℕ) D (y - l) + f0 m (P.n - m : ℕ) D (y - l) ^ 2) with hX
    have mom := H2 _ _ _ _ _ _ _ _ _ _ S y my X 0 (K / P.w + K ^ 2 * P.h ^ 2) 0 le_rfl (by positivity) le_rfl (fun l hl => by
      have ml := S.mem_l my (hl.trans (Nat.le_succ _))
      have a := S.b1 _ ml; have b := fb _ ml
      have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
      rw [hX]; show |(l:ℝ) * _| ≤ _
      rw [abs_mul, abs_of_nonneg l0]
      have : |f1 m (P.n - m : ℕ) D (y - l) + f0 m (P.n - m : ℕ) D (y - l) ^ 2| ≤ K / P.w + K ^ 2 * P.h ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add a ?_)
        rw [abs_pow, ← mul_pow]; gcongr
      calc _ ≤ l * (K / P.w + K ^ 2 * P.h ^ 2) := by gcongr
        _ = _ := by ring)
    have mom2 : |∑ l ∈ range (P.t + 1), om (P.W m D) y l * X l| ≤ M1 * (2 * K ^ 2) := by
      refine mom.trans ?_
      gcongr
      have : K / P.w ≤ K ^ 2 * P.h ^ 2 := by
        rw [div_eq_mul_one_div]
        calc K * (1 / P.w) ≤ K * (1 * P.h ^ 2) := by gcongr; exact sm.iw.trans (by gcongr; linarith)
          _ ≤ K ^ 2 * P.h ^ 2 := by rw [one_mul]; gcongr; nlinarith
      rw [zero_div, zero_div, zero_add, add_zero, div_le_iff₀ (by positivity)]; linarith
    have eL : P.L2 m D y = P.bb m D y * P.F2 m D y + iN₀ * ((∑ l ∈ range (P.t + 1), om (P.W m D) y l * X l) * P.W m D y) - 2 * iN₀ * P.F1 m D y := by
      rw [Dat.L2, Dat.F2, Dat.F1, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      have e1 : P.bb m D (y - l) = P.bb m D y + l * iN₀ := by rw [Dat.bb, Dat.bb, hiN]; ring
      have e2 : om (P.W m D) y l * X l * P.W m D y = X l * P.W m D (y - l) := by rw [om]; field_simp
      rw [e1, e2, hX]; ring
    have F1b : |P.F1 m D y| ≤ 2 * (2 * P.W m D z) := by
      rw [eF1, abs_mul, abs_of_pos Wy]
      have : |p| ≤ 2 := by
        have a := abs_le.1 p1
        rw [abs_le]; constructor <;> linarith
      gcongr
    have e : P.L2 m D y - 1 / r * P.lm * P.W m D z = P.bb m D y * (P.F2 m D y - P.lm * P.W m D z) + (P.bb m D y - 1 / r) * P.lm * P.W m D z
        + iN₀ * ((∑ l ∈ range (P.t + 1), om (P.W m D) y l * X l) * P.W m D y) - 2 * iN₀ * P.F1 m D y := by rw [eL]; ring
    have x1 : |P.bb m D y * (P.F2 m D y - P.lm * P.W m D z)| ≤ Q * (P.et * P.h) * P.W m D z := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b2').trans b2
    have x2 : |(P.bb m D y - 1 / r) * P.lm * P.W m D z| ≤ 2 * K * (P.et * P.h) * P.W m D z := by
      rw [abs_mul, abs_mul, abs_of_pos W0, abs_of_pos lam.1]
      calc _ ≤ 2 * P.h * (K * P.h) * P.W m D z := by gcongr; exacts [lam.1.le, lam.2]
        _ = 2 * K * (P.h * P.h) * P.W m D z := by ring
        _ ≤ _ := by gcongr
    have iNe : iN₀ ≤ 2 * (P.et * P.h) := by
      refine iN'.trans ?_
      have : P.h ^ 2 ≤ P.h := by nlinarith
      gcongr
    have x3 : |iN₀ * ((∑ l ∈ range (P.t + 1), om (P.W m D) y l * X l) * P.W m D y)| ≤ 4 * (M1 * (2 * K ^ 2)) * (P.et * P.h) * P.W m D z := by
      rw [abs_mul, abs_mul, abs_of_pos Wy, abs_of_pos iN0]
      calc _ ≤ 2 * (P.et * P.h) * (M1 * (2 * K ^ 2) * (2 * P.W m D z)) := by gcongr
        _ = _ := by ring
    have x4 : |2 * iN₀ * P.F1 m D y| ≤ 16 * (P.et * P.h) * P.W m D z := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * iN₀)]
      calc _ ≤ 2 * (2 * (P.et * P.h)) * (2 * (2 * P.W m D z)) := by gcongr
        _ = _ := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add x1 x2)) x3)) x4).trans ?_)
    have : 0 ≤ Q * (P.et * P.h) * P.W m D z := by positivity
    linarith
  have mono : ∀ {a b e : ℝ}, a ≤ b → 0 ≤ e → a * e * P.W m D z ≤ b * e * P.W m D z := fun h he => by gcongr
  have MM : 0 < M1 * (2 * K ^ 2) := by positivity
  refine ⟨W0, fun y hy => (W3 y hy).trans (mono (by linarith) h0.le), fun y hy => ?_, fun y hy => (core y hy).1.trans (mono (by linarith) h0.le),
    fun y hy => (core y hy).2.1.trans (mono (by linarith) eh0.le), fun y hy => (core y hy).2.2.trans (mono (by linarith) eh0.le)⟩
  have my := mm y hy
  exact wf.dfs my
end Corner
