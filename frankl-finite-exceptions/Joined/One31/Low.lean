module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.One31.Last

@[expose] public section

open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

/-- the choice in the range `1/2 ≤ α ≤ 0.775`: `t` is the weight, `e` bounds the penalty -/
theorem low_num {β : ℝ} (h1 : 0.225 ≤ β) (h2 : β ≤ 0.5) : ∃ t e : ℝ, 0 < t ∧ 1 / (1248 * (0.544 - β)) ≤ e ∧
    t * (1 - β) / 2 + β * 0.070224 / (2 * t) + e ≤ (1 - β) * (β - 0.076) := by
  rcases le_total β 0.3 with h | h
  · refine ⟨0.143, 0.00329, by norm_num, ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num at *; linarith)]; norm_num at *; linarith
    · norm_num at *; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · refine ⟨0.173, 0.01822, by norm_num, ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num at *; linarith)]; norm_num at *; linarith
    · norm_num at *; nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]

/-- the penalty through `(α - α')₊` -/
theorem pen_a {β : ℝ} (hβ1 : β < 1) {q : ℝ} {m : ℝ} (hm : m ≤ β) :
    ∃ A, 0 ≤ A ∧ (∀ y, 0 ≤ y → y ≤ 1 → (max (y - β) 0)^2 ≤ A * (y - m)^2) ∧
      A * (q^2 * (m - m^2)) ≤ q^2 * (β * (1 - β)) := by
  have h1 : 0 < 1 - m := by linarith
  refine ⟨(1 - β) / (1 - m), div_nonneg (by linarith) h1.le, fun y _ hy => ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    rcases le_total y β with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ (1 - β) * (y - m)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      simpa using this
    · rw [max_eq_left (by linarith)]
      -- (y-β)(1-m) ≤ (1-β)(y-m) and y - β ≤ y - m
      have a1 : (y - β) * (1 - m) ≤ (1 - β) * (y - m) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hy)]
      calc (y-β)^2 * (1-m) = (y-β) * ((y-β) * (1-m)) := by ring
        _ ≤ (y-m) * ((1-β) * (y-m)) := mul_le_mul (by linarith) a1 (mul_nonneg (by linarith) h1.le) (by linarith)
        _ = _ := by ring
  · have e : (1 - β) / (1 - m) * (q^2 * (m - m^2)) = q^2 * (m * (1 - β)) := by field_simp
    rw [e]
    have : m * (1 - β) ≤ β * (1 - β) := mul_le_mul_of_nonneg_right hm (by linarith)
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- the penalty through `(0.456 - α')₊` -/
theorem pen_b {β : ℝ} (hβ1 : β < 0.544) {q : ℝ} {m : ℝ} (hm : m ≤ β) :
    ∃ A, 0 ≤ A ∧ (∀ y, 0 ≤ y → y ≤ 1 → max (y - 0.544) 0 ≤ A * (y - m)^2) ∧
      A * (q^2 * (m - m^2)) ≤ q^2 / (16 * (0.544 - β)) := by
  have h1 : 0 < 0.544 - m := by linarith
  have h2 : 0 < 0.544 - β := by linarith
  refine ⟨1 / (4 * (0.544 - m)), by positivity, fun y _ _ => ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    rcases le_total y 0.544 with h | h
    · rw [max_eq_right (by linarith), zero_mul]; positivity
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg ((y - 0.544) - (0.544 - m))]
  · have a1 : 1 / (4 * (0.544 - m)) * (q^2 * (m - m^2)) = q^2 * (m - m^2) / (4 * (0.544 - m)) := by ring
    rw [a1, div_le_div_iff₀ (by positivity) (by positivity)]
    have a2 : m - m^2 ≤ 1/4 := by nlinarith [sq_nonneg (m - 1/2)]
    have a3 : 0 ≤ q^2 := sq_nonneg _
    calc q^2 * (m - m^2) * (16 * (0.544 - β)) ≤ q^2 * (1/4) * (16 * (0.544 - m)) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **Low acceptance** -/
theorem low (r : Rate l q) (g : Gr V (l+1) u v w) (hF01 : ∀ A, F A = 0 ∨ F A = 1) (hF : Inc V F)
    (hH : avg V u F ≤ 0.076) (h6 : 6 * avg V u F ≤ 1 - ld V u F) (h1 : ld V u F < 1) (h2 : 0.225 ≤ ld V u F) :
    ∃ P ⊆ V, P.card = u ∧ F P = 0 ∧ avg (V \ P) u F ≤ avg V u F ∧ 6 * avg (V \ P) u F ≤ 1 - ld (V \ P) u F := by
  have hF0 : ∀ A, 0 ≤ F A := fun A => by rcases hF01 A with h | h <;> rw [h]; norm_num
  have hF1 : ∀ A, F A ≤ 1 := fun A => by rcases hF01 A with h | h <;> rw [h]; norm_num
  have c1 := g.card1; have c2 := g.big; have c3 := g.hu; have hq := r.q0; have hq1 := r.q_small
  set U := V.erase v with hU
  have huU : u - 1 ≤ U.card := by omega
  have hvU : v ∉ U := notMem_erase _ _
  set h := avg V u F with hh
  set β := ld V u F with hβ
  have hh0 : 0 ≤ h := avg_nonneg fun A _ _ => hF0 A
  set b0 := avg U u F with hb0
  have hb00 : 0 ≤ b0 := avg_nonneg fun A _ _ => hF0 A
  have eb : b0 = h - q * (β - h) := by
    have := g.mean_without F
    rw [show (((l+1:ℕ):ℝ)) - 1 = l by push_cast; ring] at this
    rw [hb0, this, r.hq]; ring
  have hβh : h ≤ β := by
    have := g.mean_v hF
    change b0 ≤ β at this
    rw [eb] at this
    by_contra hn
    push Not at hn
    nlinarith
  have hbh : b0 ≤ h := by rw [eb]; nlinarith
  set I : Finset ℕ → ℝ := fun P => 1 - F (insert v P) with hI
  have hI0 : ∀ P, 0 ≤ I P := fun P => by simp only [hI]; linarith [hF1 (insert v P)]
  have hI1 : ∀ P, I P ≤ 1 := fun P => by simp only [hI]; linarith [hF0 (insert v P)]
  have eI : avg U (u-1) I = 1 - β := by rw [avg_sub, avg_const huU, hβ, g.ld_eq]
  set X : Finset ℕ → ℝ := fun P => avg (V \ insert v P) u F - b0 with hX
  have eX : avg U (u-1) X = 0 := by
    rw [hX, avg_sub, avg_const huU]
    simp only [g.sd]
    rw [avg_disj (by omega), sub_self]
  have hX2 : avg U (u-1) (fun P => X P ^ 2) ≤ q^2 * (h - h^2) := by
    refine (dev1 r g hF0 hF1).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    change b0 - b0^2 ≤ _
    norm_num at *; nlinarith [mul_nonneg (sub_nonneg.mpr hbh) (by linarith : 0 ≤ 1 - h - b0)]
  have hIX := cov huU hI0 hI1 eX
  rw [eI] at hIX
  have hβ1 : 0 < 1 - β := by linarith
  have hIX' : avg U (u-1) (fun P => I P * X P) ^ 2 ≤ (1-β) * β * (q^2 * (h - h^2)) := by
    refine hIX.trans ?_
    rw [show (1 - β - (1-β)^2) = (1-β) * β by ring]
    exact mul_le_mul_of_nonneg_left hX2 (mul_nonneg hβ1.le (hh0.trans hβh))
  -- it suffices to bound the mean of the total loss
  suffices key : ∃ c : ℝ, 6 * h ≤ c ∧
      avg U (u-1) (fun P => I P * X P) + avg U (u-1) (fun P => I P * max (c - 1 + ld (V \ insert v P) u F) 0) / 6 ≤
        (1 - β) * (q * (β - h)) by
    obtain ⟨c, hc, key⟩ := key
    have hm : avg U (u-1) (fun P => I P * (X P + max (c - 1 + ld (V \ insert v P) u F) 0 / 6)) ≤
        (q * (β - h)) * avg U (u-1) I := by
      rw [avg_congr (g := fun P => I P * X P + I P * max (c - 1 + ld (V \ insert v P) u F) 0 * (1/6))
        fun _ _ _ => by ring, avg_add, avg_mul_right, eI]
      linarith
    obtain ⟨P, hP, hPc, hI, hZ⟩ := pick (fun A _ _ => hI0 A) (by rw [eI]; exact hβ1) hm
    have hvP : v ∉ P := fun e => hvU (hP e)
    have a1 := le_max_left (c - 1 + ld (V \ insert v P) u F) 0
    have a2 := le_max_right (c - 1 + ld (V \ insert v P) u F) 0
    refine ⟨insert v P, insert_subset g.v_mem (hP.trans (erase_subset _ _)), by rw [card_insert_of_notMem hvP]; omega,
      ?_, ?_, ?_⟩
    · rcases hF01 (insert v P) with e | e
      · exact e
      · simp only [‹I = _›] at hI; rw [e] at hI; norm_num at hI
    all_goals simp only [hX] at hZ; rw [eb] at hZ; linarith
  rcases le_total β 0.5 with hlt | hge
  · -- `α ≥ 1/2`
    refine ⟨0.456, by norm_num at *; linarith, ?_⟩
    obtain ⟨t, e, ht, he, hn⟩ := low_num h2 hlt
    have k1 : avg U (u-1) (fun P => I P * X P) ≤ q * (t * (1 - β) / 2 + β * 0.070224 / (2 * t)) := by
      have a1 : h - h^2 ≤ 0.070224 := by norm_num at *; nlinarith
      have a3 : 0 ≤ q * (t * (1 - β) / 2 + β * 0.070224 / (2 * t)) := by
        have : 0 ≤ β := hh0.trans hβh
        positivity
      refine le_of_sq_le_sq (hIX'.trans ?_) a3
      have a4 : (1-β) * β * (q^2 * (h - h^2)) ≤ q^2 * ((1-β) * (β * 0.070224)) := by
        have : 0 ≤ q^2 * ((1-β) * β) := mul_nonneg (sq_nonneg _) (mul_nonneg hβ1.le (hh0.trans hβh))
        nlinarith [mul_le_mul_of_nonneg_left a1 this]
      refine a4.trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have e1 : (t * (1 - β) / 2 + β * 0.070224 / (2 * t))^2 - (1-β) * (β * 0.070224) =
          (t * (1 - β) / 2 - β * 0.070224 / (2 * t))^2 := by field_simp; ring
      linarith [sq_nonneg (t * (1 - β) / 2 - β * 0.070224 / (2 * t))]
    have k2 : avg U (u-1) (fun P => I P * max (0.456 - 1 + ld (V \ insert v P) u F) 0) ≤ q^2 / (16 * (0.544 - β)) := by
      refine le_trans (avg_mono fun P _ _ => ?_) (last_quad_through r g hF0 hF1 hF (φ := fun y => max (y - 0.544) 0)
        fun m _ hm _ => pen_b (by norm_num at *; linarith) hm)
      have a1 : (0.456:ℝ) - 1 + ld (V \ insert v P) u F = ld (V \ insert v P) u F - 0.544 := by ring
      rw [a1]
      exact mul_le_of_le_one_left (le_max_right _ _) (hI1 P)
    have k3 : q^2 / (16 * (0.544 - β)) / 6 ≤ q * e := by
      have a1 : 0 < 0.544 - β := by norm_num at *; linarith
      have a2 : q^2 / (16 * (0.544 - β)) / 6 = q * (q * 13 * (1 / (1248 * (0.544 - β)))) := by field_simp; norm_num
      rw [a2]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ he) hq.le
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    have k4 : q * (t * (1 - β) / 2 + β * 0.070224 / (2 * t) + e) ≤ q * ((1 - β) * (β - h)) := by
      refine mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left (by linarith) hβ1.le)) hq.le
    linarith
  · -- `α ≤ 1/2`
    refine ⟨1 - β, h6, ?_⟩
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s^2 = β := ⟨Real.sqrt β, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
    have hs1 : 0.7 ≤ s := by
      by_contra hn; push Not at hn
      norm_num at *; nlinarith
    have k1 : avg U (u-1) (fun P => I P * X P) ≤ q * ((1 - β) * (s * 0.4083)) := by
      refine le_of_sq_le_sq (hIX'.trans ?_) (by positivity)
      have a1 : h - h^2 ≤ (1-β) * 0.16667 := by norm_num at *; nlinarith [sq_nonneg h]
      calc (1-β) * β * (q^2 * (h - h^2)) ≤ (1-β) * β * (q^2 * ((1-β) * 0.16667)) := by
            have : 0 ≤ β := hh0.trans hβh
            gcongr
        _ = q^2 * (1-β)^2 * s^2 * 0.16667 := by rw [hs]; ring
        _ ≤ q^2 * (1-β)^2 * s^2 * 0.4083^2 := by
            refine mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = _ := by ring
    have k2 : avg U (u-1) (fun P => I P * max (1 - β - 1 + ld (V \ insert v P) u F) 0) ≤ q * ((1 - β) * s) := by
      refine le_of_sq_le_sq (avg_mul_sq.trans ?_) (by positivity)
      have a1 : avg U (u-1) (fun P => I P ^ 2) ≤ 1 - β := (avg_sq_le hI0 hI1).trans_eq eI
      have a2 : avg U (u-1) (fun P => max (1 - β - 1 + ld (V \ insert v P) u F) 0 ^ 2) ≤ q^2 * (β * (1-β)) := by
        refine le_trans (avg_mono fun P _ _ => ?_) (last_quad_through r g hF0 hF1 hF (φ := fun y => max (y - β) 0 ^ 2)
          fun m _ hm _ => pen_a h1 hm)
        have a1 : 1 - β - 1 + ld (V \ insert v P) u F = ld (V \ insert v P) u F - β := by ring
        rw [a1]
      calc _ ≤ (1-β) * (q^2 * (β * (1-β))) := mul_le_mul a1 a2 (avg_nonneg fun _ _ _ => sq_nonneg _) hβ1.le
        _ = _ := by rw [← hs]; ring
    have k3 : s * 0.4083 + s / 6 ≤ β - h := by
      rw [← hs] at h6 ⊢
      norm_num at *; nlinarith
    have k4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 hβ1.le) hq.le
    linarith

end One31
