module

public import StarProof.Part.CaseA

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {f F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-- the linear part of `f` -/
noncomputable def part (V : Finset ℕ) (u : ℕ) (f : Finset ℕ → ℝ) (P : Finset ℕ) : ℝ := lin (coef V u f) P
/-- the remainder of `f` after one removal -/
noncomputable def rem (V : Finset ℕ) (u : ℕ) (f : Finset ℕ → ℝ) (P : Finset ℕ) : ℝ := avg (V \ P) u (rest V u f)


section
variable (r : Rate l q) (g : Gr V (l+1) u v w)
include r g

theorem uV : u ≤ V.card := by have := g.big; omega
theorem uV' : u < V.card := by have := g.big; have := g.hu; omega

theorem part_inc (hF : Inc V F) : Inc V (part V u F) := inc_coef g.hu (uV' r g) hF
theorem avg_part : avg V u (part V u F) = 0 := avg_lin (uV r g) (coef_sum g.hu (uV r g) F)
theorem avg_mul_part (f F : Finset ℕ → ℝ) :
    avg V u (fun P => f P * part V u F P) = avg V u (fun P => part V u f P * part V u F P) :=
  avg_mul_lin g.hu (uV' r g) f (coef_sum g.hu (uV r g) F)
theorem part_sq_le : avg V u (fun P => part V u F P ^ 2) ≤ avg V u (fun P => F P ^ 2) := by
  have h := pythagoras g.hu (uV' r g) F
  have h1 : 0 ≤ avg V u (fun A => rest V u F A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h2 := sq_nonneg (avg V u F)
  change _ = _ + avg V u (fun P => part V u F P ^ 2) + _ at h
  linarith
theorem expand (F : Finset ℕ → ℝ) (hP : P ⊆ V) (hc : P.card = u) :
    avg (V \ P) u F = avg V u F - q * part V u F P + rem V u F P := by
  have h := disj_expand g.hu (by have := g.hl; omega) g.hV F hP hc
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  rw [h, r.hq]; unfold part rem; ring
theorem avg_rem : avg V u (rem V u F) = 0 := by
  unfold rem
  rw [avg_disj (by have := g.big; omega)]
  exact (rest_null g.hu (uV' r g) F).1.avg_eq_zero
theorem rem_sq : avg V u (fun P => rem V u F P ^ 2) ≤ q ^ 4 * avg V u (fun P => F P ^ 2) := by
  have h := rest_small g.hu g.hl g.hV F
  have e : (((l+1:ℕ):ℝ)) - 1 = l := by push_cast; ring
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left h (by have := r.q0; positivity : 0 ≤ q ^ 4)
  have e2 : q ^ 4 * ((l:ℝ) ^ 4 * avg V u (fun B => avg (V \ B) u (rest V u F) ^ 2)) =
      ((l:ℝ) * q) ^ 4 * avg V u (fun P => rem V u F P ^ 2) := by unfold rem; ring
  rwa [e2, r.lq, one_pow, one_mul] at h1
end

theorem part_mn (P : Finset ℕ) : part V u (mn D I) P = (∑ j ∈ I, part V u (ms D j) P) / I.card := lin_mn I P

theorem part_erase (r : Rate l q) (hi : i ∈ I) (hI : I.card = l + 1) (P : Finset ℕ) :
    part V u (mn D (I.erase i)) P = part V u (mn D I) P + q * (part V u (mn D I) P - part V u (ms D i) P) := by
  rw [part_mn, part_mn, mean_omit hi (by rw [hI]; have := r.hl; omega) (fun j => part V u (ms D j) P), hI, r.hq]
  push_cast
  rw [add_sub_cancel_right]; ring

/-- the weight that corrects the mean of a truncated density -/
theorem weight (huV : u ≤ V.card) {S G : Finset ℕ → ℝ} (hS : ∀ P, S P = 0 ∨ S P = 1)
    (hG : ∀ P, G P = 0 ∨ G P = 1) (hs : 0.844 ≤ avg V u S) :
    ∃ t, 0 ≤ t ∧ t ≤ 0.225 ∧ avg V u (fun P => S P * (0.2 + G P + t)) = 0.2 + avg V u G ∧
      avg V u (fun P => (S P * (0.2 + G P + t)) ^ 2) ≤ (1 + 1.36 ^ 2) * (0.2 + avg V u G) ^ 2 := by
  set s := avg V u S with hsd
  have hs1 : s ≤ 1 := avg_le huV fun P _ _ => by rcases hS P with h | h <;> rw [h] <;> norm_num
  have hs0 : 0 < s := by norm_num at *; linarith
  set z := 0.2 + avg V u G with hz
  set A := avg V u (fun P => S P * (0.2 + G P)) with hA
  have hz' : z = avg V u (fun P => 0.2 + G P) := by rw [avg_add, avg_const huV]
  have e1 : z - A = avg V u (fun P => (1 - S P) * (0.2 + G P)) := by
    rw [hz', hA, ← avg_sub]; exact avg_congr fun _ _ _ => by ring
  have h2 : 0 ≤ z - A := by
    rw [e1]
    refine avg_nonneg fun P _ _ => ?_
    rcases hS P with h | h <;> rcases hG P with h' | h' <;> rw [h, h'] <;> norm_num
  have h3 : z - A ≤ 1.2 * (1 - s) := by
    have e2 : 1 - s = avg V u (fun P => 1 - S P) := by rw [avg_sub, avg_const huV]
    rw [e1, e2, ← avg_mul_left]
    refine avg_mono fun P _ _ => ?_
    rcases hS P with h | h <;> rcases hG P with h' | h' <;> rw [h, h'] <;> norm_num
  have ht0 : 0 ≤ (z - A) / s := div_nonneg h2 hs0.le
  have ht1 : (z - A) / s ≤ 0.225 := by rw [div_le_iff₀ hs0]; norm_num at *; linarith
  set t := (z - A) / s with ht
  have hm : avg V u (fun P => S P * (0.2 + G P + t)) = z := by
    rw [avg_congr (g := fun P => S P * (0.2 + G P) + S P * t) fun _ _ _ => by ring, avg_add, avg_mul_right, ← hA, ← hsd, ht,
      mul_div_cancel₀ _ hs0.ne']; ring
  refine ⟨t, ht0, ht1, hm, ?_⟩
  have h4 : avg V u (fun P => (S P * (0.2 + G P + t)) ^ 2) ≤ 1.625 * z - 0.285 * s := by
    rw [← hm, hsd, ← avg_mul_left, ← avg_mul_left, ← avg_sub]
    refine avg_mono fun P _ _ => ?_
    rcases hS P with h | h <;> rcases hG P with h' | h' <;> rw [h, h'] <;> norm_num at * <;> nlinarith
  refine h4.trans ?_
  norm_num at *; nlinarith [sq_nonneg (z - 0.285)]

/-- `E W R` for centred `R` -/
theorem weight_rem (huV : u ≤ V.card) {W R : Finset ℕ → ℝ} {z s : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s)
    (hW : avg V u W = z) (hW2 : avg V u (fun P => W P ^ 2) ≤ (1 + 1.36 ^ 2) * z ^ 2) (hR : avg V u R = 0)
    (hR2 : avg V u (fun P => R P ^ 2) ≤ s ^ 2) : avg V u (fun P => W P * R P) ≤ 1.36 * z * s := by
  have e : avg V u (fun P => W P * R P) = avg V u (fun P => (W P - z) * R P) := by
    rw [avg_congr (f := fun P => (W P - z) * R P) (g := fun P => W P * R P - z * R P) (fun _ _ _ => by ring),
      avg_sub, avg_mul_left]
    change _ = _ - z * avg V u R
    rw [hR]; ring
  rw [e]
  refine le_of_sq_le_sq ((avg_mul_sq).trans ?_) (by positivity)
  rw [avg_var huV hW]
  have h2 : avg V u (fun P => W P ^ 2) - z ^ 2 ≤ 1.36 ^ 2 * z ^ 2 := by linarith
  have h3 : 0 ≤ avg V u (fun P => R P ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  calc _ ≤ 1.36 ^ 2 * z ^ 2 * s ^ 2 := mul_le_mul h2 hR2 h3 (by positivity)
    _ = _ := by ring

theorem Inc.neg_mul {f g : Finset ℕ → ℝ} (hf0 : ∀ P, 0 ≤ f P) (hg0 : ∀ P, 0 ≤ g P) (hf : Inc V (fun P => -f P))
    (hg : Inc V (fun P => -g P)) : Inc V (fun P => -(f P * g P)) := fun A hA x hx y hy hyA hxy => by
  have h1 := neg_le_neg_iff.mp (hf A hA x hx y hy hyA hxy)
  have h2 := neg_le_neg_iff.mp (hg A hA x hx y hy hyA hxy)
  exact neg_le_neg (mul_le_mul h1 h2 (hg0 _) (hf0 _))

/-- association for a decreasing function -/
theorem assoc_neg (huV : u ≤ V.card) {f g : Finset ℕ → ℝ} (hf : Inc V (fun P => -f P)) (hg : Inc V g) :
    avg V u (fun P => f P * g P) ≤ avg V u f * avg V u g := by
  have h := association _ V rfl u _ _ huV hf hg
  have e1 : avg V u (fun P => -f P) = -1 * avg V u f := by rw [← avg_mul_left]; exact avg_congr fun _ _ _ => by ring
  have e2 : avg V u (fun P => -f P * g P) = -1 * avg V u (fun P => f P * g P) := by
    rw [← avg_mul_left]; exact avg_congr fun _ _ _ => by ring
  rw [e1, e2] at h; linarith

/-- gain of one row: `f` the missing indicator, `Λ` the linear part, `G` the sign test, `B` the bad event -/
theorem gain_row (huV : u ≤ V.card) {G B Λ : Finset ℕ → ℝ} {t p : ℝ} (hf : ∀ P, f P = 0 ∨ f P = 1)
    (hfu : Inc V f) (hG : ∀ P, G P = 0 ∨ G P = 1) (hB : ∀ P, B P = 0 ∨ B P = 1) (hBu : Inc V (fun P => -B P))
    (hΛu : Inc V Λ) (hΛ : avg V u Λ = 0) (hBp : avg V u B ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 0.225) :
    avg V u (fun P => G P * Λ P) - 1.425 * avg V u (fun P => f P * Λ P) -
        (avg V u f + p) * avg V u (fun P => max (Λ P) 0) ≤
      avg V u (fun P => ((1 - f P) * (1 - B P) * (0.2 + G P + t)) * Λ P) := by
  have he : 0 ≤ avg V u (fun P => f P * Λ P) := by
    have := association _ V rfl u _ _ huV hfu hΛu; rw [hΛ, mul_zero] at this; exact this
  set g := avg V u (fun P => max (Λ P) 0) with hg
  have hg0 : 0 ≤ g := avg_nonneg fun _ _ _ => le_max_right _ _
  have hm : avg V u (fun P => max (-Λ P) 0) = g := by
    have e : avg V u (fun P => max (Λ P) 0 - max (-Λ P) 0) = 0 := by
      refine Eq.trans (avg_congr fun P _ _ => ?_) hΛ
      rcases le_total 0 (Λ P) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [avg_sub] at e; linarith
  have hnegu : Inc V (fun P => -max (-Λ P) 0) := fun A hA x hx y hy hyA hxy =>
    neg_le_neg (max_le_max (neg_le_neg (hΛu A hA x hx y hy hyA hxy)) le_rfl)
  have hposu : Inc V (fun P => max (Λ P) 0) := fun A hA x hx y hy hyA hxy => max_le_max (hΛu A hA x hx y hy hyA hxy) le_rfl
  have ha : avg V u (fun P => f P * max (-Λ P) 0) ≤ avg V u f * g := by
    have h := assoc_neg huV hnegu hfu
    rw [hm] at h
    refine le_trans (le_of_eq (avg_congr fun _ _ _ => mul_comm _ _)) (h.trans_eq (mul_comm _ _))
  have hb : avg V u (fun P => B P * max (Λ P) 0) ≤ p * g :=
    (assoc_neg huV hBu hposu).trans (mul_le_mul_of_nonneg_right hBp hg0)
  have hf1 : Inc V (fun P => -(1 - f P)) := fun A hA x hx y hy hyA hxy => by
    have := hfu A hA x hx y hy hyA hxy; simp only; linarith
  have hc : avg V u (fun P => ((1 - f P) * B P) * Λ P) ≤ 0 := by
    have h1 : ∀ P, 0 ≤ 1 - f P := fun P => by rcases hf P with h | h <;> rw [h] <;> norm_num
    have h2 : ∀ P, 0 ≤ B P := fun P => by rcases hB P with h | h <;> rw [h] <;> norm_num
    have := assoc_neg huV (Inc.neg_mul h1 h2 hf1 hBu) hΛu
    rwa [hΛ, mul_zero] at this
  have key : avg V u (fun P => G P * Λ P + (0.2 + t) * Λ P - (1.2 + t) * (f P * Λ P) - f P * max (-Λ P) 0 -
      B P * max (Λ P) 0 - (0.2 + t) * (((1 - f P) * B P) * Λ P)) ≤
      avg V u (fun P => ((1 - f P) * (1 - B P) * (0.2 + G P + t)) * Λ P) := by
    refine avg_mono fun P _ _ => ?_
    have a1 := le_max_left (-Λ P) 0
    have a2 := le_max_right (-Λ P) 0
    have a3 := le_max_left (Λ P) 0
    have a4 := le_max_right (Λ P) 0
    set y := Λ P
    set M := max (-y) 0
    set N := max y 0
    rcases hf P with h | h <;> rcases hG P with h' | h' <;> rcases hB P with h'' | h'' <;> rw [h, h', h''] <;> linarith
  rw [avg_sub, avg_sub, avg_sub, avg_sub, avg_add, avg_mul_left, avg_mul_left, avg_mul_left] at key
  change avg V u (fun P => G P * Λ P) + _ * avg V u Λ - _ - _ - _ - _ ≤ _ at key
  rw [hΛ] at key
  have c1 := mul_le_mul_of_nonneg_right ht1 he
  have c2 := mul_nonneg (by linarith : 0 ≤ 0.2 + t) (neg_nonneg.mpr hc)
  norm_num at *; linarith

end Parts
