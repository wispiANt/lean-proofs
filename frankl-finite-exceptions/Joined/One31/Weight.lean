module

public import Joined.One31.High

@[expose] public section

open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

/-- the gain: `E W L ≥ p g - (1 + η) σ²` with `p = 1 - 0.076 - 0.015`. Here `f` is the missing indicator, `B` the bad
event, `L` the linear part. -/
theorem gain (huV : u ≤ V.card) {f B L : Finset ℕ → ℝ} {η s2 : ℝ} (hη : 0 < η) (hf : ∀ P, f P = 0 ∨ f P = 1)
    (hfu : Inc V f) (hB : ∀ P, B P = 0 ∨ B P = 1) (hBu : Inc V (fun P => -B P)) (hLu : Inc V L) (hL : avg V u L = 0)
    (hfL : avg V u (fun P => f P * L P) = s2) (hf1 : avg V u f ≤ 0.076) (hB1 : avg V u B ≤ 0.015) :
    0.909 * avg V u (fun P => max (L P) 0) - (1 + η) * s2 ≤
      avg V u (fun P => ((1 - f P) * (1 - B P) * (η + ind (0 < L P))) * L P) := by
  set g := avg V u (fun P => max (L P) 0) with hg
  have hg0 : 0 ≤ g := avg_nonneg fun _ _ _ => le_max_right _ _
  have hm : avg V u (fun P => max (-L P) 0) = g := by
    have e : avg V u (fun P => max (L P) 0 - max (-L P) 0) = 0 := by
      refine Eq.trans (avg_congr fun P _ _ => ?_) hL
      rcases le_total 0 (L P) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [avg_sub] at e; linarith
  have hnegu : Inc V (fun P => -max (-L P) 0) := fun A hA x hx y hy hyA hxy =>
    neg_le_neg (max_le_max (neg_le_neg (hLu A hA x hx y hy hyA hxy)) le_rfl)
  have hposu : Inc V (fun P => max (L P) 0) := fun A hA x hx y hy hyA hxy => max_le_max (hLu A hA x hx y hy hyA hxy) le_rfl
  have ha : avg V u (fun P => f P * max (-L P) 0) ≤ 0.076 * g := by
    have h := assoc_neg huV hnegu hfu
    rw [hm] at h
    refine (le_of_eq (avg_congr fun _ _ _ => mul_comm _ _)).trans (h.trans ?_)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf1 hg0
  have hb : avg V u (fun P => B P * max (L P) 0) ≤ 0.015 * g :=
    (assoc_neg huV hBu hposu).trans (mul_le_mul_of_nonneg_right hB1 hg0)
  have hf2 : Inc V (fun P => -(1 - f P)) := fun A hA x hx y hy hyA hxy => by
    have := hfu A hA x hx y hy hyA hxy; simp only; linarith
  have hc : avg V u (fun P => ((1 - f P) * B P) * L P) ≤ 0 := by
    have h1 : ∀ P, 0 ≤ 1 - f P := fun P => by rcases hf P with h | h <;> rw [h] <;> norm_num
    have h2 : ∀ P, 0 ≤ B P := fun P => by rcases hB P with h | h <;> rw [h] <;> norm_num
    have := assoc_neg huV (Inc.neg_mul h1 h2 hf2 hBu) hLu
    rwa [hL, mul_zero] at this
  have key : avg V u (fun P => max (L P) 0 + η * L P - (1 + η) * (f P * L P) - f P * max (-L P) 0 -
      B P * max (L P) 0 - η * (((1 - f P) * B P) * L P)) ≤
      avg V u (fun P => ((1 - f P) * (1 - B P) * (η + ind (0 < L P))) * L P) := by
    refine avg_mono fun P _ _ => ?_
    by_cases h0 : 0 < L P
    · rw [ind_of h0, max_eq_left h0.le, max_eq_right (by linarith)]
      have := mul_pos hη h0
      rcases hf P with h | h <;> rcases hB P with h'' | h'' <;> rw [h, h''] <;> linarith
    · push Not at h0
      rw [ind_not (not_lt.mpr h0), max_eq_right h0, max_eq_left (by linarith)]
      have := mul_nonneg hη.le (neg_nonneg.mpr h0)
      rcases hf P with h | h <;> rcases hB P with h'' | h'' <;> rw [h, h''] <;> linarith
  rw [avg_sub, avg_sub, avg_sub, avg_sub, avg_add, avg_mul_left, avg_mul_left, avg_mul_left, hfL] at key
  change _ + η * avg V u L - _ - _ - _ - _ ≤ _ at key
  rw [hL] at key
  have c2 := mul_nonneg hη.le (neg_nonneg.mpr hc)
  norm_num at *; linarith

/-- first and second moment of the weight -/
theorem weight (huV : u ≤ V.card) {S G : Finset ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hS : ∀ P, S P = 0 ∨ S P = 1)
    (hG : ∀ P, G P = 0 ∨ G P = 1) (hs : 0.909 ≤ avg V u S) :
    0 < avg V u (fun P => S P * (η + G P)) ∧
      avg V u (fun P => (S P * (η + G P)) ^ 2) ≤
        (1 + 1/(4*η*(1+η)))/0.909 * avg V u (fun P => S P * (η + G P)) ^ 2 := by
  set z := avg V u (fun P => S P * (η + G P)) with hz
  set s := avg V u S with hsd
  have h1 : η * s ≤ z := by
    rw [hz, hsd, ← avg_mul_left]
    refine avg_mono fun P _ _ => ?_
    rcases hS P with h | h <;> rcases hG P with h' | h' <;> rw [h, h'] <;> linarith
  have h2 : avg V u (fun P => (S P * (η + G P)) ^ 2) ≤ (1 + 2*η) * z - η*(1+η) * s := by
    rw [hz, hsd, ← avg_mul_left, ← avg_mul_left, ← avg_sub]
    refine avg_mono fun P _ _ => le_of_eq ?_
    rcases hS P with h | h <;> rcases hG P with h' | h' <;> rw [h, h'] <;> ring
  have hz0 : 0 < z := lt_of_lt_of_le (mul_pos hη (by linarith)) h1
  refine ⟨hz0, h2.trans ?_⟩
  have h3 : η*(1+η) * 0.909 ≤ η*(1+η) * s := mul_le_mul_of_nonneg_left hs (by positivity)
  have h4 : (1 + 1/(4*η*(1+η)))/0.909 * z^2 = (1+2*η)^2 * z^2 / (4 * (η*(1+η) * 0.909)) := by field_simp; ring
  rw [h4]
  refine le_trans (by linarith : _ ≤ (1 + 2*η) * z - η*(1+η) * 0.909) ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((1 + 2*η) * z - 2 * (η*(1+η) * 0.909))]

/-- **High acceptance** -/
theorem high (r : Rate l q) (g : Gr V (l+1) u v w) (hF01 : ∀ A, F A = 0 ∨ F A = 1) (hF : Inc V F)
    (hH : avg V u F ≤ 0.076) (hβ : ld V u F ≤ 0.225) :
    ∃ P ⊆ V, P.card = u ∧ F P = 0 ∧ avg (V \ P) u F ≤ avg V u F + 0.23 * q^2 ∧ ld (V \ P) u F ≤ 0.544 := by
  have hF0 : ∀ A, 0 ≤ F A := fun A => by rcases hF01 A with h | h <;> rw [h]; norm_num
  have hF1 : ∀ A, F A ≤ 1 := fun A => by rcases hF01 A with h | h <;> rw [h]; norm_num
  have huV := uV r g; have hbig := g.big; have hq := r.q0
  obtain ⟨η, hη, h1, h2⟩ := fine_part r g hF01 hF hH hβ
  set L := part V u F with hL
  set s2 := avg V u (fun P => L P ^ 2) with hs2
  set h := avg V u F with hh
  obtain ⟨m1, m2⟩ := moments r g hF01
  change s2 ≤ h at m1
  change avg V u (fun P => rem V u F P ^ 2) ≤ q^4 * (h - s2) at m2
  have hfL : avg V u (fun P => F P * L P) = s2 := by
    rw [hL, avg_mul_part r g F F]; exact avg_congr fun _ _ _ => (pow_two _).symm
  have hBle := bad_le r g hF0 hF1 hF hβ
  have hgain := gain huV hη hF01 hF (B := bad V u F) bad01 (bad_anti (by omega) hF) (part_inc r g hF) (avg_part r g) hfL hH hBle
  have hS01 : ∀ P, (1 - F P) * (1 - bad V u F P) = 0 ∨ (1 - F P) * (1 - bad V u F P) = 1 := fun P => by
    rcases hF01 P with a | a <;> rcases bad01 (V := V) (u := u) (F := F) P with b | b <;> rw [a, b] <;> norm_num
  have hS : 0.909 ≤ avg V u (fun P => (1 - F P) * (1 - bad V u F P)) := by
    have e : 1 - avg V u F - avg V u (bad V u F) = avg V u (fun P => 1 - F P - bad V u F P) := by
      rw [avg_sub, avg_sub, avg_const huV]
    have h3 : 1 - avg V u F - avg V u (bad V u F) ≤ avg V u (fun P => (1 - F P) * (1 - bad V u F P)) := by
      rw [e]
      refine avg_mono fun P _ _ => ?_
      rcases hF01 P with a | a <;> rcases bad01 (V := V) (u := u) (F := F) P with b | b <;> rw [a, b] <;> norm_num
    norm_num at *; linarith
  obtain ⟨w1, w2⟩ := weight huV hη hS01 (G := fun P => ind (0 < L P))
    (fun P => by by_cases e : 0 < L P
                 · exact .inr (ind_of e)
                 · exact .inl (ind_not e)) hS
  set W : Finset ℕ → ℝ := fun P => (1 - F P) * (1 - bad V u F P) * (η + ind (0 < L P)) with hW
  change 0 < avg V u W at w1
  change avg V u (fun P => W P ^ 2) ≤ _ * avg V u W ^ 2 at w2
  change _ ≤ avg V u (fun P => W P * L P) at hgain
  set z := avg V u W with hz
  -- the remainder
  have hR : avg V u (fun P => W P * rem V u F P) ≤ z * (0.23 * q^2) := by
    have e : avg V u (fun P => W P * rem V u F P) = avg V u (fun P => (W P - z) * rem V u F P) := by
      rw [avg_congr (f := fun P => (W P - z) * rem V u F P) (g := fun P => W P * rem V u F P - z * rem V u F P)
        (fun _ _ _ => by ring), avg_sub, avg_mul_left]
      change _ = _ - z * avg V u (rem V u F)
      rw [avg_rem r g]; ring
    rw [e]
    refine le_of_sq_le_sq ((avg_mul_sq).trans ?_) (by positivity)
    rw [avg_var huV hz.symm]
    set k := (1 + 1/(4*η*(1+η)))/0.909
    have a1 : avg V u (fun P => W P ^ 2) - z^2 ≤ (k - 1) * z^2 := by linarith
    have a2 : 0 ≤ avg V u (fun P => rem V u F P ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
    have a3 : 0 ≤ (k - 1) * z^2 := by
      refine le_trans ?_ a1
      rw [← avg_var huV hz.symm]; exact avg_nonneg fun _ _ _ => sq_nonneg _
    calc _ ≤ (k - 1) * z^2 * (q^4 * (h - s2)) := mul_le_mul a1 m2 a2 a3
      _ = z^2 * q^4 * ((k - 1) * (h - s2)) := by ring
      _ ≤ z^2 * q^4 * 0.23^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hmean : avg V u (fun P => W P * avg (V \ P) u F) ≤ (h + 0.23 * q^2) * z := by
    have e : avg V u (fun P => W P * avg (V \ P) u F) =
        z * h - q * avg V u (fun P => W P * L P) + avg V u (fun P => W P * rem V u F P) := by
      rw [hz, ← avg_mul_right, ← avg_mul_left, ← avg_sub, ← avg_add]
      refine avg_congr fun P hP hc => ?_
      rw [expand r g F hP hc]; ring
    rw [e]
    have : 0 ≤ q * avg V u (fun P => W P * L P) := mul_nonneg hq.le (by linarith)
    linarith
  have hW0 : ∀ P, 0 ≤ W P := fun P => by
    have := ind_nonneg (0 < L P)
    rcases hS01 P with a | a <;> simp only [hW] <;> rw [a] <;> linarith
  obtain ⟨P, hP, hPc, p1, p2⟩ := pick (fun A _ _ => hW0 A) w1 hmean
  refine ⟨P, hP, hPc, ?_, p2, ?_⟩
  · rcases hF01 P with e | e
    · exact e
    · simp only [hW] at p1; rw [e] at p1; norm_num at p1
  · by_contra e
    push Not at e
    have : bad V u F P = 1 := ind_of ⟨hPc, e⟩
    simp only [hW] at p1; rw [this] at p1; norm_num at p1

end One31
