module

public import FixedProof.Corner.CalcR

@[expose] public section

/-! Bounds for `pf = F' / W`: `pf = 1 + O(h)`, `pf' = Φ'/2 + O(e/w)`, `pf'' = Φ''/2 + Φ'²/6 + O(e/w²)`, `e = h + 1/(w h²)`. -/
open Finset
namespace Corner

/-- the relative error -/
noncomputable def er (h w : ℝ) : ℝ := h + 1 / (w * h ^ 2)

theorem rb1 {C K h w : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hh : 0 < h) (h1 : h ≤ 1) (hw : 1 ≤ w) :
    K * (h ^ 3 / w + 1 / w ^ 2) / h + C / w * (K * (h ^ 4 + h / w)) / h ^ 2 + 0 / h ^ 3 ≤ 2 * C * K * (er h w / w) := by
  have w0 : 0 < w := by linarith
  have e : K * (h ^ 3 / w + 1 / w ^ 2) / h + C / w * (K * (h ^ 4 + h / w)) / h ^ 2 + 0 / h ^ 3
      = K * (1 + C) * (h ^ 2 / w + 1 / (w ^ 2 * h)) := by field_simp; ring
  have e2 : er h w / w = h / w + 1 / (w ^ 2 * h ^ 2) := by rw [er]; field_simp
  rw [e, e2]
  have a : h ^ 2 / w ≤ h / w := by gcongr; nlinarith
  have b : 1 / (w ^ 2 * h) ≤ 1 / (w ^ 2 * h ^ 2) := by gcongr 1 / (_ * ?_); nlinarith
  calc K * (1 + C) * (h ^ 2 / w + 1 / (w ^ 2 * h)) ≤ K * (C + C) * (h / w + 1 / (w ^ 2 * h ^ 2)) := by gcongr
    _ = _ := by ring

theorem rb2 {C K h w : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hh : 0 < h) (h1 : h ≤ 1) (hw : 1 ≤ w) :
    K * (h ^ 2 / w ^ 2 + 1 / w ^ 3) / h + (2 * (C / w * (K * (h ^ 3 / w + 1 / w ^ 2))) + C / w ^ 2 * (K * (h ^ 4 + h / w))) / h ^ 2
      + (C / w) ^ 2 * (K * (h ^ 4 + h / w)) / h ^ 3 ≤ 5 * C ^ 2 * K * (er h w / w ^ 2) := by
  have w0 : 0 < w := by linarith
  have e : K * (h ^ 2 / w ^ 2 + 1 / w ^ 3) / h + (2 * (C / w * (K * (h ^ 3 / w + 1 / w ^ 2))) + C / w ^ 2 * (K * (h ^ 4 + h / w))) / h ^ 2
      + (C / w) ^ 2 * (K * (h ^ 4 + h / w)) / h ^ 3
      = K * (h / w ^ 2 + 1 / (w ^ 3 * h)) + 2 * C * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2))
        + C * K * (h ^ 2 / w ^ 2 + 1 / (w ^ 3 * h)) + C ^ 2 * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2)) := by field_simp; ring
  have e2 : er h w / w ^ 2 = h / w ^ 2 + 1 / (w ^ 3 * h ^ 2) := by rw [er]; field_simp
  rw [e, e2]
  have a : h ^ 2 / w ^ 2 ≤ h / w ^ 2 := by gcongr; nlinarith
  have b : 1 / (w ^ 3 * h) ≤ 1 / (w ^ 3 * h ^ 2) := by gcongr 1 / (_ * ?_); nlinarith
  have c2 : C ≤ C ^ 2 := by nlinarith
  have c1 : 1 ≤ C ^ 2 := by nlinarith
  calc _ ≤ C ^ 2 * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2)) + 2 * C ^ 2 * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2))
        + C ^ 2 * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2)) + C ^ 2 * K * (h / w ^ 2 + 1 / (w ^ 3 * h ^ 2)) := by
        gcongr
        · nlinarith
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem Sys.pf_bounds (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → 4 * C * h ≤ 1 → ∀ z ∈ Set.Ioo (A + t + 1) B,
    |pf t W Φ z - 1| ≤ K * h ∧ |pf1 t W Φ Φ1 z - Φ1 z / 2| ≤ K * (er h w / w) ∧
    |pf2 t W Φ Φ1 Φ2 z - (Φ2 z / 2 + Φ1 z ^ 2 / 6)| ≤ K * (er h w / w ^ 2) := by
  obtain ⟨K, hK, HE⟩ := Sys.E_bounds C hC
  obtain ⟨M, hM, HM⟩ := moments C hC
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  refine ⟨5 * C ^ 2 + 5 * C ^ 2 * K * M, by nlinarith [mul_pos (mul_pos (pow_pos hC0 2) hK0) hM0],
    fun h w t A B W Φ Φ1 Φ2 Φ3 S hCh z hz => ?_⟩
  have hh := S.h0; have hw := S.w0; have hh1 := S.h1
  have hw1 := S.w1
  have cw : 0 ≤ C / w := by positivity
  have hhw : 1 / w ≤ h ^ 2 := by rw [div_le_iff₀ hw]; linarith [S.wh]
  have zl : ∀ l : ℕ, l ≤ t + 1 → z - l ∈ Set.Ioo A B := fun l hl => S.mem_l hz hl
  have z0 := S.mem_z hz
  have hE : ∀ l ≤ t, _ := fun l hl => HE h w t A B W Φ Φ1 Φ2 Φ3 S hCh (z - l) (zl l (by omega)) (by
    have := zl (l + 1) (by omega); push_cast at this; rwa [← sub_sub] at this)
  have d1 : ∀ l ≤ t + 1, |dl Φ z l| ≤ C / w * l := fun l hl => by
    have := S.dPhi (zl l hl) z0 (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rw [sub_sub_cancel] at this; rwa [dl, abs_sub_comm]
  have d2 : ∀ l ≤ t + 1, |dl Φ1 z l| ≤ C / w ^ 2 * l := fun l hl => by
    have := S.dPhi1 (zl l hl) z0 (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rw [sub_sub_cancel] at this; rwa [dl, abs_sub_comm]
  -- tails
  have T0 := S.om_tail hz
  have T1 := S.om_pos hz (le_refl (t + 1))
  have iw : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have iw0 : 0 < w⁻¹ := by positivity
  have T3 : om W z (t + 1) ≤ 1 / w ^ 3 := T0.trans (by
    rw [one_div, ← inv_pow]; exact pow_le_pow_of_le_one iw0.le iw (by norm_num))
  have y0 := zl _ (le_refl (t + 1))
  set y := z - ((t + 1 : ℕ) : ℝ) with hy
  have Py : |Φ y| ≤ 1 / 4 := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo y y0))]; linarith [S.hi y y0]
  have Pz : |Φ z| ≤ C * h := by
    rw [abs_of_nonneg ((div_nonneg hh.le hC0.le).trans (S.lo z z0))]; linarith [S.hi z z0]
  have Pz4 : |Φ z| ≤ 1 / 4 := by linarith
  have cw1 : C / w ≤ 1 := by
    have : C / w = C * (1 / w) := by ring
    rw [this]; nlinarith
  have Q0 : |P0 Φ y| ≤ 2 := by
    rw [P0, abs_le]; have := abs_le.1 Py; constructor <;> nlinarith
  have mulq : ∀ a b : ℝ, |a| ≤ 1 / 4 → |a * b / 6| ≤ |b| / 6 := fun a b ha => by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := abs_nonneg b; gcongr; nlinarith
  have half : ∀ b : ℝ, |b / 2| = |b| / 2 := fun b => by rw [abs_div, abs_two]
  have b1y := S.b1 y y0; have b2y := S.b2 y y0; have b1z := S.b1 z z0; have b2z := S.b2 z z0
  have Q1 : |P1 Φ Φ1 y| ≤ C / w := by
    rw [P1]; refine (abs_add_le _ _).trans ?_
    rw [half]; linarith [mulq _ (Φ1 y) Py, abs_nonneg (Φ1 y)]
  have c2w : (0:ℝ) ≤ C / w ^ 2 := by positivity
  have sq : ∀ b : ℝ, |b| ≤ C / w → |b ^ 2 / 6| ≤ C ^ 2 / w ^ 2 / 6 := fun b hb => by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6), ← div_pow]; gcongr
  have c2w' : C / w ^ 2 ≤ C ^ 2 / w ^ 2 := by gcongr; nlinarith
  have Q2 : |P2 Φ Φ1 Φ2 y| ≤ C ^ 2 / w ^ 2 := by
    rw [P2]; refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl)).trans ?_)
    rw [half]; linarith [mulq _ (Φ2 y) Py, abs_nonneg (Φ2 y), sq _ b1y]
  have c2w1 : C ^ 2 / w ^ 2 ≤ 1 := by rw [← div_pow]; exact pow_le_one₀ cw cw1
  have D1 : |dl Φ z (t + 1)| ≤ 1 := by
    rw [dl]; exact (abs_sub _ _).trans (by change |Φ y| + |Φ z| ≤ 1; linarith)
  have D2 : |dl Φ1 z (t + 1)| ≤ 2 := by
    rw [dl]; exact (abs_sub _ _).trans (by change |Φ1 y| + |Φ1 z| ≤ 2; linarith)
  have h3 : 1 / w ^ 3 ≤ er h w / w ^ 2 := by
    have : 1 / w ^ 3 = 1 / w / w ^ 2 := by field_simp
    rw [this]; gcongr
    have : (0:ℝ) < 1 / (w * h ^ 2) := by positivity
    rw [er]; nlinarith
  have h32 : er h w / w ^ 2 ≤ er h w / w := by
    have : 0 ≤ er h w := by rw [er]; positivity
    gcongr er h w / ?_; nlinarith
  have hKM : (0:ℝ) ≤ C ^ 2 * K * M := by positivity
  have c1 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have cC : C ≤ C ^ 2 := by nlinarith
  have hE0 : 0 ≤ er h w := by rw [er]; positivity
  have hE1 : 0 ≤ er h w / w := by positivity
  have hE2 : 0 ≤ er h w / w ^ 2 := by positivity
  have tailb : ∀ X : ℝ, |X| ≤ 4 * C ^ 2 → |om W z (t + 1) * X| ≤ 4 * C ^ 2 * (1 / w ^ 3) := fun X hX => by
    rw [abs_mul, abs_of_pos T1, mul_comm]; gcongr
  refine ⟨?_, ?_, ?_⟩
  · have s := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => E0 W Φ (z - l)) (K * (h ^ 4 + h / w)) 0 0 (by positivity) le_rfl le_rfl
      (fun l hl => by simpa using (hE l hl).1)
    have tl := tailb (P0 Φ y) (by linarith)
    rw [S.pf_eq hz, P0]
    have e : 1 + Φ z / 2 + Φ z ^ 2 / 12 - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l)
        - om W z (t + 1) * P0 Φ y - 1 = (Φ z / 2 + Φ z ^ 2 / 12) - ∑ l ∈ range (t + 1), om W z l * E0 W Φ (z - l)
        - om W z (t + 1) * P0 Φ y := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have a1 : |Φ z / 2 + Φ z ^ 2 / 12| ≤ C * h := by
      have := abs_le.1 Pz; rw [abs_le]; constructor <;> nlinarith
    have a2 : K * (h ^ 4 + h / w) / h + 0 / h ^ 2 + 0 / h ^ 3 ≤ 2 * K * h := by
      have : K * (h ^ 4 + h / w) / h + 0 / h ^ 2 + 0 / h ^ 3 = K * (h ^ 3 + 1 / w) := by field_simp; ring
      rw [this]
      have h3 : h ^ 3 ≤ h := pow_le_of_le_one hh.le hh1 (by norm_num)
      have h2 : h ^ 2 ≤ h := pow_le_of_le_one hh.le hh1 (by norm_num)
      nlinarith
    have a3 : 1 / w ^ 3 ≤ h := by
      have : 1 / w ^ 3 ≤ 1 / w := by gcongr; exact le_self_pow₀ hw1 (by norm_num)
      nlinarith
    have a4 := mul_le_mul_of_nonneg_left a2 hM0.le
    have a5 : 4 * C ^ 2 * (1 / w ^ 3) ≤ 4 * C ^ 2 * h := by gcongr
    have a6 : K * M * h ≤ C ^ 2 * K * M * h := by
      have : 0 ≤ K * M * h := by positivity
      nlinarith
    have a7 : C * h ≤ C ^ 2 * h := by gcongr
    have a8 : 0 ≤ K * M * h := by positivity
    linarith
  · have s := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))
      (K * (h ^ 3 / w + 1 / w ^ 2)) (C / w * (K * (h ^ 4 + h / w))) 0 (by positivity) (by positivity) le_rfl
      (fun l hl => by
        obtain ⟨q0, q1, -⟩ := hE l hl
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul (d1 l (by omega)) q0 (abs_nonneg _) (by positivity)
        linarith)
    have tl := tailb (dl Φ z (t + 1) * P0 Φ y + P1 Φ Φ1 y) (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul D1 Q0 (abs_nonneg _) zero_le_one
      linarith)
    rw [pf1, P1]
    have e : ∀ a b c d : ℝ, a + b - c - d - a = b - c - d := fun a b c d => by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have a1 : |Φ z * Φ1 z / 6| ≤ C ^ 2 * (er h w / w) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      have x1 : |Φ z| * |Φ1 z| ≤ C * h * (C / w) := by gcongr
      have x2 : C * h * (C / w) = C ^ 2 * (h / w) := by ring
      have x3 : h / w ≤ er h w / w := by
        gcongr; rw [er]; have : (0:ℝ) < 1 / (w * h ^ 2) := by positivity
        linarith
      have x4 : 0 ≤ C ^ 2 * (h / w) := by positivity
      have x5 := mul_le_mul_of_nonneg_left x3 (sq_nonneg C)
      linarith
    have a4 := mul_le_mul_of_nonneg_left (rb1 hC hK hh hh1 hw1) hM0.le
    have a5 : 4 * C ^ 2 * (1 / w ^ 3) ≤ 4 * C ^ 2 * (er h w / w) :=
      mul_le_mul_of_nonneg_left (h3.trans h32) (by positivity)
    have a6 : C * (K * M * (er h w / w)) ≤ C ^ 2 * (K * M * (er h w / w)) := by gcongr
    have a8 : 0 ≤ C ^ 2 * (K * M * (er h w / w)) := by positivity
    linarith
  · have s := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => dl Φ z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))
      + (dl Φ1 z l * E0 W Φ (z - l) + dl Φ z l * E1 W Φ Φ1 (z - l) + E2 W Φ Φ1 Φ2 (z - l)))
      (K * (h ^ 2 / w ^ 2 + 1 / w ^ 3))
      (2 * (C / w * (K * (h ^ 3 / w + 1 / w ^ 2))) + C / w ^ 2 * (K * (h ^ 4 + h / w)))
      ((C / w) ^ 2 * (K * (h ^ 4 + h / w))) (by positivity) (by positivity) (by positivity)
      (fun l hl => by
        obtain ⟨q0, q1, q2⟩ := hE l hl
        have g1 := d1 l (by omega); have g2 := d2 l (by omega)
        have x1 : |dl Φ z l * E0 W Φ (z - l)| ≤ C / w * l * (K * (h ^ 4 + h / w)) := by rw [abs_mul]; gcongr
        have x2 : |dl Φ z l * E1 W Φ Φ1 (z - l)| ≤ C / w * l * (K * (h ^ 3 / w + 1 / w ^ 2)) := by rw [abs_mul]; gcongr
        have x3 : |dl Φ1 z l * E0 W Φ (z - l)| ≤ C / w ^ 2 * l * (K * (h ^ 4 + h / w)) := by rw [abs_mul]; gcongr
        have x4 : |dl Φ z l * (dl Φ z l * E0 W Φ (z - l) + E1 W Φ Φ1 (z - l))|
            ≤ C / w * l * (C / w * l * (K * (h ^ 4 + h / w)) + K * (h ^ 3 / w + 1 / w ^ 2)) := by
          rw [abs_mul]; have := (abs_add_le _ _).trans (add_le_add x1 q1); gcongr
        have := (abs_add_le _ _).trans (add_le_add x4 ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add x3 x2)) q2)))
        refine this.trans (le_of_eq ?_); ring)
    have tl := tailb (dl Φ z (t + 1) * (dl Φ z (t + 1) * P0 Φ y + P1 Φ Φ1 y)
      + (dl Φ1 z (t + 1) * P0 Φ y + dl Φ z (t + 1) * P1 Φ Φ1 y + P2 Φ Φ1 Φ2 y)) (by
      have x1 : |dl Φ z (t + 1) * P0 Φ y| ≤ 1 * 2 := by rw [abs_mul]; gcongr
      have x3 : |dl Φ1 z (t + 1) * P0 Φ y| ≤ 2 * (C / w) * 2 := by
        have : |dl Φ1 z (t + 1)| ≤ 2 * (C / w) := by
          rw [dl]; exact (abs_sub _ _).trans (by change |Φ1 y| + |Φ1 z| ≤ _; linarith)
        rw [abs_mul]; gcongr
      have x2 : |dl Φ z (t + 1) * P1 Φ Φ1 y| ≤ 1 * (C / w) := by rw [abs_mul]; gcongr
      have x4 : |dl Φ z (t + 1) * (dl Φ z (t + 1) * P0 Φ y + P1 Φ Φ1 y)| ≤ 1 * (1 * 2 + C / w) := by
        rw [abs_mul]; have := (abs_add_le _ _).trans (add_le_add x1 Q1); gcongr
      refine ((abs_add_le _ _).trans (add_le_add x4 ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add x3 x2)) Q2)))).trans ?_
      have : C / w ≤ 1 / 16 := by
        have : C / w = C * (1 / w) := by ring
        rw [this]; nlinarith
      linarith)
    rw [pf2, P2]
    have e : ∀ a b c d : ℝ, a + b - c - d - a = b - c - d := fun a b c d => by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have a1 : |Φ z * Φ2 z / 6| ≤ C ^ 2 * (er h w / w ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      have x1 : |Φ z| * |Φ2 z| ≤ C * h * (C / w ^ 2) := by gcongr
      have x2 : C * h * (C / w ^ 2) = C ^ 2 * (h / w ^ 2) := by ring
      have x3 : h / w ^ 2 ≤ er h w / w ^ 2 := by
        gcongr; rw [er]; have : (0:ℝ) < 1 / (w * h ^ 2) := by positivity
        linarith
      have x4 : 0 ≤ C ^ 2 * (h / w ^ 2) := by positivity
      have x5 := mul_le_mul_of_nonneg_left x3 (sq_nonneg C)
      linarith
    have a4 := mul_le_mul_of_nonneg_left (rb2 hC hK hh hh1 hw1) hM0.le
    have a5 : 4 * C ^ 2 * (1 / w ^ 3) ≤ 4 * C ^ 2 * (er h w / w ^ 2) := by gcongr
    linarith

end Corner
