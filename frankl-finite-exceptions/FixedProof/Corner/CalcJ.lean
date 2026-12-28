module

public import FixedProof.Corner.CalcG

@[expose] public section

/-! The turn `J` and the envelope `B`. -/
open Finset
namespace Corner
variable {r : ℕ} {C₀ K E δ : ℝ} {P : Dat r}

/-- `D` in the range of the descent (doubled) -/
def DJ (P : Dat r) (D : ℝ) : Prop := (P.d:ℝ) ≤ D ∧ D ≤ P.d + 2 * P.ep * P.t

structure JF (P : Dat r) (D : ℝ) (J : ℕ) : Prop where
  j1 : 1 ≤ J
  jw : |(J:ℝ) - P.w| ≤ P.et * P.w / 2
  pos : 0 ≤ P.g (J - 1) D
  neg : P.g J D < 0

namespace Fac
variable (F : Fac C₀ K E δ P) (hδ : δ ≤ 1 / 2000)
include F

theorem ep_le : P.ep ≤ P.et / 100 := by
  have h1 := F.e0; have := F.Ke; have := F.K1
  have wf := (F.wf (m := ⌊P.w⌋₊) (D := P.d) ⟨by
    have a := Nat.floor_le F.w0.le; have b := Nat.lt_floor_add_one P.w
    have := F.B.et_big (δ := δ)
    rw [abs_le]
    have c : 1 ≤ 3 * P.et * P.w := by
      have h2 := F.B.sw; have h3 := F.B.iw
      have : 1 ≤ P.et * P.t := by
        have e1 : P.et ≤ 1 := by nlinarith
        have h4 := F.B.st
        have h5 : P.sg ^ 3 ≤ P.et := (pow_le_of_le_one F.B.s0.le ((F.B.se.trans F.B.ee).trans e1) (by norm_num)).trans (F.B.se.trans F.B.ee)
        exact h4.trans (by gcongr)
      have : P.et * P.t ≤ P.et * P.w := by gcongr; exact F.B.tw
      linarith
    constructor <;> linarith, le_rfl, by linarith [show (0:ℝ) ≤ 3 * P.et * P.t by positivity]⟩)
  have := wf.sm.e2
  rw [← F.B.t2, sq]
  nlinarith

include hδ
theorem dj_win {D : ℝ} (h : DJ P D) {s : ℕ} (hs : |(s:ℝ) - P.w| ≤ 2 * P.et * P.w) : P.Win s D := by
  refine ⟨hs, h.1, h.2.trans ?_⟩
  have := F.B.ee; have : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  gcongr

/-- existence of the turn -/
theorem turn (hE : 100 * (E + 8 * r ^ 2) * P.et ≤ 1) {D : ℝ} (h : DJ P D) : ∃ J, P.J D = J ∧ JF P D J := by
  have ew := F.ew hδ; have w0 := F.w0; have e0 := F.e0; have h0 := F.h0; have r3 := F.r3
  have θ0 := F.θ0
  have r0 : (0:ℝ) < r := by linarith
  set s0 := ⌊P.w⌋₊ with hs0
  have a := Nat.floor_le w0.le; have b := Nat.lt_floor_add_one P.w
  rw [← hs0] at a b
  set j := ⌈P.et * P.w / 4⌉₊ with hj
  have j1 := Nat.le_ceil (P.et * P.w / 4); have j2 := Nat.ceil_lt_add_one (show 0 ≤ P.et * P.w / 4 by positivity)
  rw [← hj] at j1 j2
  have et3 : P.et ≤ 1 / 100 := F.B.ed.trans (hδ.trans (by norm_num))
  have w1 : P.et * P.w ≤ 1 / 100 * P.w := by gcongr
  have js : j ≤ s0 := by
    have : (j:ℝ) ≤ s0 := by linarith
    exact_mod_cast this
  obtain ⟨s1, hs1⟩ : ∃ s1, s0 = s1 + j := ⟨s0 - j, by omega⟩
  have hs1' : (s0:ℝ) = s1 + j := by rw [hs1]; push_cast; ring
  have W : ∀ s : ℕ, |(s:ℝ) - P.w| ≤ 2 * P.et * P.w → P.Win s D := fun s hs => F.dj_win hδ h hs
  have Ws1 := W s1 (by rw [abs_le]; constructor <;> linarith)
  have Ws0 := W s0 (by rw [abs_le]; constructor <;> linarith)
  have Ws2 := W (s0 + j) (by push_cast; rw [abs_le]; constructor <;> linarith)
  -- value at `s0`
  have Wd : P.Win s0 P.d := ⟨Ws0.1, le_rfl, by linarith [show (0:ℝ) ≤ 2 * P.et * P.t by positivity]⟩
  have g0 := abs_le.1 (F.g0 s0 (by rw [abs_le]; constructor <;> linarith))
  have gd := F.gD hδ Wd Ws0 h.1
  have thi := (F.wf (F.win0 hδ Ws0)).thi
  have t0 : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
  have ep0 := F.B.p0
  have hep : P.h ≤ P.ep := F.B.hs.trans F.B.se
  have gd2 : 2 * r * ((D - P.d) / P.w) ≤ 8 * r ^ 2 * (P.ep * P.h) := by
    have : (D - P.d) / P.w ≤ 4 * r * (P.ep * P.h) := by
      rw [div_le_iff₀ w0]
      calc D - P.d ≤ 2 * P.ep * P.t := by linarith [h.2]
        _ ≤ 2 * P.ep * (2 * r * P.h * P.w) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * r * (4 * r * (P.ep * P.h)) := by gcongr
      _ = _ := by ring
  have hh2 : E * P.h ^ 2 ≤ E * (P.ep * P.h) := by
    have := F.E1
    rw [sq]; gcongr
  have gb : |P.g s0 D| ≤ P.et * P.h / 100 := by
    have : (E + 8 * r ^ 2) * (P.ep * P.h) ≤ P.et * P.h / 100 := by
      calc _ = 100 * (E + 8 * r ^ 2) * P.et * (P.et * P.h / 100) := by rw [← F.B.t2]; ring
        _ ≤ 1 * (P.et * P.h / 100) := by gcongr
        _ = _ := one_mul _
    rw [abs_le]; constructor <;> linarith [g0.1, g0.2, gd.1, gd.2]
  have gb := abs_le.1 gb
  have big : P.et * P.h / 100 < j * (r * (P.h / P.w) / 16) := by
    calc P.et * P.h / 100 < P.et * P.h * (3 / 64) := by have := mul_pos e0 h0; linarith
      _ = P.et * P.w / 4 * (3 * (P.h / P.w) / 16) := by field_simp; ring
      _ ≤ _ := by gcongr
  have m1 := F.gmono hδ Ws1 j (by rw [← hs1]; exact Ws0)
  rw [← hs1] at m1
  have m2 := F.gmono hδ Ws0 j Ws2
  have p1 : 0 < P.g s1 D := by linarith [m1.1]
  have p2 : P.g (s0 + j) D < 0 := by linarith [m2.1]
  -- `findGreatest`
  classical
  set Q : ℕ → Prop := fun m => 1 ≤ m ∧ |(m : ℝ) - P.w| ≤ 2 * P.et * P.w ∧ 0 ≤ P.g (m - 1) D with hQ
  have eJ : P.J D = Nat.findGreatest Q P.n := by rw [Dat.J]
  have mn : s0 + j < P.n := (F.wf (F.win0 hδ Ws2)).mn
  have mn1 : s0 + j + 1 < P.n := (F.wf (F.win1 hδ Ws2)).mn
  have Q1 : Q (s1 + 1) := ⟨by omega, by push_cast; rw [abs_le]; constructor <;> linarith, by simpa using p1.le⟩
  set J := Nat.findGreatest Q P.n with hJ
  have Q2 : Q J := Nat.findGreatest_spec (by omega) Q1
  have J1 : s1 + 1 ≤ J := Nat.le_findGreatest (by omega) Q1
  have WJ1 : P.Win (J - 1) D := W _ (by
    have c := abs_le.1 Q2.2.1
    have : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub Q2.1]; simp
    have : (s1:ℝ) + 1 ≤ J := by exact_mod_cast J1
    rw [abs_le]; constructor <;> linarith)
  have J2 : J ≤ s0 + j := by
    by_contra hc
    obtain ⟨k, hk⟩ : ∃ k, J - 1 = s0 + j + k := ⟨J - 1 - (s0 + j), by omega⟩
    have := (F.gmono hδ Ws2 k (by rw [← hk]; exact WJ1)).1
    rw [← hk] at this
    have h3 : 0 ≤ (k:ℝ) * (r * (P.h / P.w) / 16) := by positivity
    linarith [Q2.2.2]
  have J1' : (s1:ℝ) + 1 ≤ J := by exact_mod_cast J1
  have J2' : (J:ℝ) ≤ s0 + j := by exact_mod_cast J2
  refine ⟨J, eJ, Q2.1, by rw [abs_le]; constructor <;> linarith, Q2.2.2, ?_⟩
  by_contra hc
  have := Nat.le_findGreatest (P := Q) (m := J + 1) (n := P.n) (by omega)
    ⟨by omega, by push_cast; rw [abs_le]; constructor <;> linarith, by simpa using not_lt.1 hc⟩
  omega

variable {D : ℝ} {J : ℕ} (hD : DJ P D) (hJ : JF P D J)
include hD hJ

theorem jw0 : P.Win J D := F.dj_win hδ hD (hJ.jw.trans (by have := mul_pos F.e0 F.w0; linarith))
theorem jw1 : P.Win (J - 1) D := F.dj_win hδ hD (by
  have c := abs_le.1 hJ.jw; have := F.ew hδ
  have : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ.j1]; simp
  rw [abs_le]; constructor <;> linarith)

theorem g_iff {s : ℕ} (hs : P.Win s D) : 0 ≤ P.g s D ↔ s + 1 ≤ J := by
  have θ0 := F.θ0; have r3 := F.r3
  have a0 : 0 ≤ r * (P.h / P.w) / 16 := by positivity
  constructor
  · intro h
    by_contra hc
    obtain ⟨k, rfl⟩ : ∃ k, s = J + k := ⟨s - J, by omega⟩
    have := (F.gmono hδ (F.jw0 hδ hD hJ) k hs).1
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) a0
    linarith [hJ.neg]
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, J - 1 = s + k := ⟨J - 1 - s, by omega⟩
    have := (F.gmono hδ hs k (by rw [← hk]; exact F.jw1 hδ hD hJ)).1
    rw [← hk] at this
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) a0
    linarith [hJ.pos]

/-- bounds of `-g` above the turn -/
theorem g_above (k : ℕ) (hs : P.Win (J + k) D) : k * (r * (P.h / P.w) / 16) < -P.g (J + k) D ∧
    -P.g (J + k) D ≤ (k + 1) * (5 * (r * (P.h / P.w))) := by
  have a := F.gmono hδ (F.jw0 hδ hD hJ) k hs
  have e : J - 1 + 1 = J := by have := hJ.j1; omega
  have b := F.gs hδ (F.jw1 hδ hD hJ)
  rw [e] at b
  constructor <;> linarith [hJ.neg, hJ.pos, a.1, a.2, b.2]

theorem B_low {s : ℕ} (hs : P.Win s D) (h : s + 1 ≤ J) : P.B (s + 1) D = P.x (s + 1) := by
  rw [Dat.B, if_pos ((F.g_iff hδ hD hJ hs).2 h)]

theorem B_J : P.B J D = P.x J := by
  have := F.B_low hδ hD hJ (F.jw1 hδ hD hJ) (by have := hJ.j1; omega)
  rwa [Nat.sub_add_cancel hJ.j1] at this

/-- below the turn, also at the edge of the window -/
theorem B_low' {u : ℕ} (hs : P.Win (u + 1) D) (h : u + 1 ≤ J) : P.B (u + 1) D = P.x (u + 1) := by
  rcases h.eq_or_lt with h | h
  · rw [h]; exact F.B_J hδ hD hJ
  · have a := (F.g_iff hδ hD hJ hs).2 h
    have b := (F.gs' hδ (F.win0 hδ hs) (F.win1 hδ hs)).1
    have := F.θ0; have := F.r3
    have c : 0 ≤ r * (P.h / P.w) / 16 := by positivity
    rw [Dat.B, if_pos (by linarith)]

theorem B_rec (k : ℕ) (hs : P.Win (J + k) D) : P.B (J + k + 1) D = P.B (J + k) D + P.H (J + k) D (P.B (J + k) D) := by
  rw [Dat.B, if_neg]
  rw [F.g_iff hδ hD hJ hs]; omega

/-- the envelope above the turn -/
theorem env (k : ℕ) (hs : k = 0 ∨ P.Win (J + k - 1) D) : 0 ≤ P.B (J + k) D - P.x (J + k) ∧
    P.B (J + k) D - P.x (J + k) ≤ 10 * (P.h / P.w) * k ^ 2 ∧ 10 * (P.h / P.w) * k ^ 2 ≤ P.et * P.t := by
  have ew := F.ew hδ; have w0 := F.w0; have e0 := F.e0; have h0 := F.h0; have r3 := F.r3
  have θ0 := F.θ0
  have r0 : (0:ℝ) < r := by linarith
  have wf := F.wf (F.win0 hδ (F.jw0 hδ hD hJ))
  have et3 : P.et ≤ 1 / 300 := wf.sm.e2
  have kw : ∀ k : ℕ, (k = 0 ∨ P.Win (J + k - 1) D) → (k:ℝ) ≤ 3 * (P.et * P.w) := fun k hs => by
    rcases hs with rfl | hs
    · simp; positivity
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp; positivity
      · have a := abs_le.1 hs.1; have b := abs_le.1 hJ.jw
        have e : ((J + k - 1 : ℕ) : ℝ) = J + k - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e] at a; linarith
  have small : ∀ k : ℕ, (k:ℝ) ≤ 3 * (P.et * P.w) → 10 * (P.h / P.w) * k ^ 2 ≤ P.et * P.t := fun k hk => by
    have h1 : P.h * P.w ≤ P.t := by
      have := wf.tlo; have : 0 < P.h * P.w := by positivity
      nlinarith
    calc _ ≤ 10 * (P.h / P.w) * (3 * (P.et * P.w)) ^ 2 := by gcongr
      _ = 90 * P.et ^ 2 * (P.h * P.w) := by field_simp; ring
      _ ≤ 90 * P.et ^ 2 * P.t := by gcongr
      _ = 90 * P.et * (P.et * P.t) := by ring
      _ ≤ 1 * (P.et * P.t) := by gcongr; linarith
      _ = _ := one_mul _
  suffices h : 0 ≤ P.B (J + k) D - P.x (J + k) ∧ P.B (J + k) D - P.x (J + k) ≤ 10 * (P.h / P.w) * k ^ 2 from
    ⟨h.1, h.2, small k (kw k hs)⟩
  induction k with
  | zero => simp [F.B_J hδ hD hJ]
  | succ k ih =>
    have hs : P.Win (J + k) D := by simpa using hs
    have k1 : k = 0 ∨ P.Win (J + k - 1) D := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inl h
      · exact Or.inr (F.win_mid hδ (F.jw0 hδ hD hJ) hs (by omega) (by omega))
    obtain ⟨y0, y1⟩ := ih k1
    have kk := kw (k + 1) (Or.inr (by simpa using hs))
    push_cast at kk
    have ys := small k (kw k k1)
    have rB : P.Rk (J + k) (P.B (J + k) D) := by
      show |_| ≤ _
      rw [abs_of_nonneg y0]; linarith [wf.et0]
    have L := abs_le.1 (F.lip (F.win1 hδ hs) (F.rk hδ rB) (F.rk hδ (F.rkx hδ _)))
    rw [abs_of_nonneg y0] at L
    obtain ⟨g1, g2⟩ := F.g_above hδ hD hJ k hs
    have eH : P.H (J + k) D (P.x (J + k)) = 1 / r - P.g (J + k) D / r := by rw [Dat.g]; field_simp; ring
    have eB := F.B_rec hδ hD hJ k hs
    have ex : P.x (J + k + 1) = P.x (J + k) + 1 / r := x_succ P _
    have e1 : P.B (J + (k + 1)) D - P.x (J + (k + 1)) = (P.B (J + k) D - P.x (J + k)) + (-P.g (J + k) D) / r
        + (P.H (J + k) D (P.B (J + k) D) - P.H (J + k) D (P.x (J + k))) := by
      rw [← add_assoc, eB, ex, eH]; ring
    set y := P.B (J + k) D - P.x (J + k)
    have yw : 2 / P.w * y ≤ 1 / 2 * y := by
      refine mul_le_mul_of_nonneg_right ?_ y0
      rw [div_le_iff₀ w0]
      have := wf.sm.w6; have := wf.sm.w1
      nlinarith [wf.sm.w6, (one_div_le_one_div_of_le (by norm_num) r3 : (1:ℝ) / r ≤ 1 / 3)]
    have kpos : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have G1 : 0 ≤ (-P.g (J + k) D) / r := div_nonneg (by
      have : 0 ≤ k * (r * (P.h / P.w) / 16) := by positivity
      linarith) r0.le
    have G2 : (-P.g (J + k) D) / r ≤ 5 * (P.h / P.w) * (k + 1) := by
      rw [div_le_iff₀ r0]; linarith
    rw [e1]
    refine ⟨by linarith [L.1], ?_⟩
    have y2 : 2 / P.w * y ≤ (P.h / P.w) * k := by
      calc 2 / P.w * y ≤ 2 / P.w * (10 * (P.h / P.w) * k ^ 2) := by gcongr
        _ = (P.h / P.w) * k * (20 * (k / P.w)) := by ring
        _ ≤ (P.h / P.w) * k * 1 := by
          gcongr
          have : (k:ℝ) / P.w ≤ 3 * P.et := by rw [div_le_iff₀ w0]; linarith
          linarith
        _ = _ := mul_one _
    push_cast
    have : 0 ≤ (P.h / P.w) * k := by positivity
    linarith [L.2]

/-- `G` above the turn -/
theorem G_above (k : ℕ) (hs : P.Win (J + k) D) : 0 < P.G (J + k) D ∧ P.G (J + k) D ≤ 6 * (r * (P.h / P.w)) * (k + 1) ∧
    (1 ≤ k → (r * (P.h / P.w)) * (k + 1) / 64 ≤ P.G (J + k) D) ∧ P.G J D = -P.g J D := by
  have ew := F.ew hδ; have w0 := F.w0; have e0 := F.e0; have h0 := F.h0; have r3 := F.r3
  have θ0 := F.θ0
  have r0 : (0:ℝ) < r := by linarith
  have wf := F.wf (F.win0 hδ (F.jw0 hδ hD hJ))
  have et3 : P.et ≤ 1 / 2000 := F.B.ed.trans (hδ.trans (by norm_num))
  have k1 : k = 0 ∨ P.Win (J + k - 1) D := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inl h
    · exact Or.inr (F.win_mid hδ (F.jw0 hδ hD hJ) hs (by omega) (by omega))
  obtain ⟨y0, y1, ys⟩ := F.env hδ hD hJ k k1
  have rB : P.Rk (J + k) (P.B (J + k) D) := by
    show |_| ≤ _
    rw [abs_of_nonneg y0]; linarith [wf.et0]
  have L := abs_le.1 (F.lip (F.win1 hδ hs) (F.rk hδ rB) (F.rk hδ (F.rkx hδ _)))
  rw [abs_of_nonneg y0] at L
  obtain ⟨g1, g2⟩ := F.g_above hδ hD hJ k hs
  have eH : r * P.H (J + k) D (P.x (J + k)) = 1 - P.g (J + k) D := by rw [Dat.g]; ring
  have gn : ¬ 0 ≤ P.g (J + k) D := by rw [F.g_iff hδ hD hJ hs]; omega
  have eG : P.G (J + k) D = -P.g (J + k) D + r * (P.H (J + k) D (P.B (J + k) D) - P.H (J + k) D (P.x (J + k))) := by
    rw [Dat.G, if_neg gn, F.B_rec hδ hD hJ k hs]; linear_combination eH
  have G0 : P.G J D = -P.g J D := by
    have : ¬ 0 ≤ P.g J D := not_le.2 hJ.neg
    rw [Dat.G, if_neg this]
    have := F.B_rec hδ hD hJ 0 (F.jw0 hδ hD hJ)
    simp only [add_zero] at this
    rw [this, F.B_J hδ hD hJ, Dat.g]; ring
  have kpos : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have kw : (k:ℝ) ≤ 3 * (P.et * P.w) := by
    have a := abs_le.1 hs.1; have b := abs_le.1 hJ.jw
    push_cast at a; linarith
  set y := P.B (J + k) D - P.x (J + k)
  have y2 : 2 / P.w * y ≤ (P.h / P.w) * k * (60 * P.et) := by
    calc 2 / P.w * y ≤ 2 / P.w * (10 * (P.h / P.w) * k ^ 2) := by gcongr
      _ = (P.h / P.w) * k * (20 * (k / P.w)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (k:ℝ) / P.w ≤ 3 * P.et := by rw [div_le_iff₀ w0]; linarith
        linarith
  have y0' : 0 ≤ (P.h / P.w) * k := by positivity
  have y3 : 2 / P.w * y ≤ (P.h / P.w) * k * (1 / 32) := y2.trans (by gcongr; linarith)
  have L1 := mul_le_mul_of_nonneg_left (L.1.trans' (neg_le_neg y3)) r0.le
  have L2 := mul_le_mul_of_nonneg_left (L.2.trans y3) r0.le
  have tk : 0 ≤ r * ((P.h / P.w) * k) := by positivity
  have tr : 0 < r * (P.h / P.w) := by positivity
  rw [eG]
  refine ⟨by linarith, by linarith, fun h1 => ?_, G0⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast h1
  have := mul_le_mul_of_nonneg_left h1 tr.le
  linarith
end Fac

/-- the condition on `δ` for the turn -/
theorem fac_turn (r : ℕ) : ∃ C₀ K E : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ 1 ≤ E ∧ ∀ δ : ℝ, 0 < δ → Ev r fun P => Fac C₀ K E δ P ∧ P.et ≤ 1 / 2000 ∧
    ∀ D, DJ P D → JF P D (P.J D) := by
  obtain ⟨C₀, K, E, h1, h2, h3, H⟩ := fac_ev r
  refine ⟨C₀, K, E, h1, h2, h3, fun δ hδ => ?_⟩
  have p : 0 < 100 * (E + 8 * r ^ 2) := by positivity
  refine (H (min δ (min (1 / 2000) (1 / (100 * (E + 8 * r ^ 2))))) (by simp only [lt_min_iff]; exact ⟨hδ, by norm_num, by positivity⟩)).imp fun P F => ?_
  have l2 := (min_le_right δ _).trans (min_le_left (1 / 2000) (1 / (100 * (E + 8 * r ^ 2))))
  refine ⟨⟨{ F.B with ed := F.B.ed.trans (min_le_left _ _), tt := le_trans (one_div_le_one_div_of_le (by simp only [lt_min_iff]; exact ⟨hδ, by norm_num, by positivity⟩) (min_le_left _ _)) F.B.tt }, F.K1, F.E1, F.Ke, F.Ee, F.wf, F.hf, F.step, F.rais, F.g0⟩,
    F.B.ed.trans l2, fun D h => ?_⟩
  have e : 100 * (E + 8 * r ^ 2) * P.et ≤ 1 := by
    calc _ ≤ 100 * (E + 8 * r ^ 2) * (1 / (100 * (E + 8 * r ^ 2))) := by
          gcongr; exact F.B.ed.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = 1 := by field_simp
  obtain ⟨J, h4, h5⟩ := F.turn l2 e h
  rw [h4]; exact h5
end Corner
