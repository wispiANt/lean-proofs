module

public import FixedProof.Scores.L41

@[expose] public section

/-! # Lemma 41 on two label sets, assembled -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {d : Fin n → ℝ} {Q β : ℝ}

/-- `F(X_T) - Z_T` against rank `0` -/
theorem FZ_transfer (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) (hU : 0 < U.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hd : Score U V d Q) (hQ : √Q ≤ D) (hz : Siz U.card V.card B κ e β) :
    n2 U V (fun w w' => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w') - zs d (XT f κ e B L w w') (YT f κ e B L w w')) ^ 2 ≤
      n2 U V (fun w w' => rw' κ e 0 (FF r U V f κ e B L) w w' - rw' κ e 0 (zs d) w w') ^ 2 +
        40960 * r ^ 2 * D ^ 2 * (D + B) * (1 / (p₁ ^ 4 * U.card) + β) := by
  have hp := hn.hp
  have hβ := hz.hβ
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hn.LB.1
  have Ur : (0 : ℝ) < U.card := by exact_mod_cast hU
  have Q0 : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hd.qU
  have qs := Real.sqrt_nonneg Q
  have q2 : Q ≤ D ^ 2 := by rw [← Real.sq_sqrt Q0]; exact pow_le_pow_left₀ qs hQ 2
  have key := (((ste_F h hn hUV hU hD1 hD).sub (ste_Z hn.toNum hd hβ hz.b1 hz.b4)).transfer h hn.toNum.room hn.LB.2 hD1 hD)
  rw [n2_sq, n2_sq]
  have k := (abs_le.1 key).2
  set g : ℝ := 1 / (p₁ ^ 4 * U.card) with hg
  have g0 : 0 < g := by positivity
  have e1 : 64 * r * D / (p₁ ^ 4 * U.card) = 64 * r * D * g := by rw [hg]; ring
  have e2 : 6144 * (r : ℝ) ^ 2 * D ^ 2 / (p₁ ^ 4 * U.card) = 6144 * r ^ 2 * D ^ 2 * g := by rw [hg]; ring
  rw [e1, e2] at k
  have D0 : 0 < D := by linarith
  have b1 : 2 * (2 * r * D + 3 * √Q) ≤ 10 * r * D := by nlinarith
  have b2 : 64 * r * D * g + β * (5 * √Q) ≤ 64 * r * D * (g + β) := by
    have : β * (5 * √Q) ≤ β * (64 * r * D) := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have b3 : 2 * (6144 * r ^ 2 * D ^ 2 * g + 4 * β * Q) ≤ 12288 * r ^ 2 * D ^ 2 * (g + β) := by
    have : 4 * β * Q ≤ β * (6144 * r ^ 2 * D ^ 2) := by
      have : 4 * Q ≤ 6144 * r ^ 2 * D ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (by linarith : (1 : ℝ) ≤ r)) (sq_nonneg D)]
      nlinarith
    linarith
  have t1 : 64 * D * (2 * (2 * r * D + 3 * √Q)) * (64 * r * D * g + β * (5 * √Q)) ≤ 64 * D * (10 * r * D) * (64 * r * D * (g + β)) := by gcongr
  have t2 := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 2 * B)
  have t3 : 64 * D * (10 * r * D) * (64 * r * D * (g + β)) + 2 * B * (12288 * r ^ 2 * D ^ 2 * (g + β)) ≤ 40960 * r ^ 2 * D ^ 2 * (D + B) * (g + β) := by
    have : 0 ≤ (r : ℝ) ^ 2 * D ^ 2 * B * (g + β) := by positivity
    nlinarith
  simp only [atR, rw'] at k ⊢
  linarith

set_option maxHeartbeats 1000000 in
/-- `T - Z₀` against `T - Z_T` -/
theorem TZ_transfer (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hd : Score U V d Q) (hQ : √Q ≤ D) (hz : Siz U.card V.card B κ e β) :
    |n2 U V (fun w w' => (co f κ e B L w w' : ℝ) - rw' κ e 0 (zs d) w w') ^ 2 -
      n2 U V (fun w w' => (co f κ e B L w w' : ℝ) - zs d (XT f κ e B L w w') (YT f κ e B L w w')) ^ 2| ≤ 2112 * D ^ 2 * (D + B) * β := by
  have hβ := hz.hβ
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hn.LB.1
  have Q0 : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hd.qU
  have qs := Real.sqrt_nonneg Q
  have q2 : √Q * √Q = Q := Real.mul_self_sqrt Q0
  have k1 := abs_le.1 ((ste_Z hn hd hβ hz.b1 hz.b4).transfer h hn.room hn.LB.2 hD1 hD)
  have k2 := abs_le.1 (cross_TZ h hn hd hz hD1 hD)
  have ex : ∀ Z : Od U → Od V → ℝ, n2 U V (fun w w' => (co f κ e B L w w' : ℝ) - Z w w') ^ 2 =
      E2 U V (fun w w' => (co f κ e B L w w' : ℝ) ^ 2) - 2 * E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * Z w w') + E2 U V fun w w' => Z w w' ^ 2 := by
    intro Z; rw [n2_sq, ← E2_mul, ← E2_sub, ← E2_add]; congr 1; funext w w'; ring
  rw [ex, ex fun w w' => zs d (XT f κ e B L w w') (YT f κ e B L w w')]
  have D0 : 0 < D := by linarith
  have q3 : Q ≤ D ^ 2 := by rw [← q2]; nlinarith
  have t1 : 64 * D * (3 * √Q) * (β * (5 * √Q)) ≤ 960 * D ^ 3 * β := by
    calc _ = 960 * D * β * (√Q * √Q) := by ring
      _ ≤ 960 * D * β * D ^ 2 := by rw [q2]; gcongr
      _ = _ := by ring
  have t2 : 2 * (B : ℝ) * (4 * β * Q) ≤ 8 * B * D ^ 2 * β := by
    calc _ = 8 * B * β * Q := by ring
      _ ≤ 8 * B * β * D ^ 2 := by gcongr
      _ = _ := by ring
  have t3 : 64 * D ^ 2 * (β * (9 * √Q)) ≤ 576 * D ^ 3 * β := by
    calc _ = 576 * D ^ 2 * β * √Q := by ring
      _ ≤ 576 * D ^ 2 * β * D := by gcongr
      _ = _ := by ring
  have t4 : 0 ≤ (B : ℝ) * D ^ 2 * β := by positivity
  simp only [atR, rw'] at k1 k2 ⊢
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem alg41 {X Y Z G W E k s x : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ k * Y + G) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hs : 0 < s) (W0 : 0 ≤ W) (E0 : 0 ≤ E)
    (a1 : x ≤ X ^ 2 + E) (a2 : Y ^ 2 - Z ^ 2 ≤ W) : x ≤ (1 + s) * k ^ 2 * Z ^ 2 + (1 + 1 / s) * G ^ 2 + (1 + s) * (E + W) := by
  have X2 : X ^ 2 ≤ (1 + s) * k ^ 2 * Y ^ 2 + (1 + 1 / s) * G ^ 2 := by
    refine (pow_le_pow_left₀ X0 X1 2).trans ?_
    have h : 0 ≤ (s * (k * Y) - G) ^ 2 / s := by positivity
    have e : (s * (k * Y) - G) ^ 2 / s = s * (k * Y) ^ 2 - 2 * (k * Y) * G + 1 / s * G ^ 2 := by field_simp; ring
    rw [e] at h; linarith
  have k2 : k ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  have c0 : k ^ 2 * Y ^ 2 ≤ k ^ 2 * Z ^ 2 + W := by
    have := mul_le_mul_of_nonneg_left (by linarith : Y ^ 2 ≤ Z ^ 2 + W) (sq_nonneg k)
    have := mul_le_mul_of_nonneg_right k2 W0
    linarith
  have c1 := mul_le_mul_of_nonneg_left c0 (by linarith : 0 ≤ 1 + s)
  have := mul_nonneg hs.le E0
  linarith

/-- **Lemma 41** on two label sets. `κ₁ = (1 + s) ((r-1) ρ²)²` with any `s > 0`; for `ρ` near `1/(r-1)` this is below `1`. -/
theorem lemma41 (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) (hU : 0 < U.card) (hV : 0 < V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hd : Score U V d Q) (hQ : √Q ≤ D) (hz : Siz U.card V.card B κ e β)
    {ρ θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hc : ∀ j, Lev.cf U.card κ.toNat κ.toNat j ≤ ρ ^ j) (hc' : ∀ j, Lev.cf V.card e.toNat e.toNat j ≤ ρ ^ j)
    (t1 : |(r - 1) * (κ / (U.card - κ : ℝ)) - 1| ≤ θ) (t2 : |(r - 1) * (e / (V.card - e : ℝ)) - 1| ≤ θ) {μ : ℝ}
    (hμ : μ = E2 U V fun w w' => (co f κ e B L w w' : ℝ))
    (orth : ∀ a c c', E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - μ - rw' κ e 0 (zs d) w w') * rw' κ e 0 (aff a c c') w w') = 0)
    {k' : ℝ} (hk : (r - 1) * ρ ^ 2 ≤ k') (hk0 : 0 ≤ k') (hk1 : k' ≤ 1) {s : ℝ} (hs : 0 < s) :
    n2 U V (fun w w' => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w') - zs d (XT f κ e B L w w') (YT f κ e B L w w')) ^ 2 ≤
      (1 + s) * k' ^ 2 * n2 U V (fun w w' => (co f κ e B L w w' : ℝ) - zs d (XT f κ e B L w w') (YT f κ e B L w w')) ^ 2 +
        (1 + 1 / s) * ((r - 1) * |μ| + 4 * θ * D + (r - 1) * (64 * D ^ 2 / (p₁ ^ 4 * (min U.card V.card : ℕ)))) ^ 2 +
          (1 + s) * (43072 * r ^ 2 * D ^ 2 * (D + B) * (1 / (p₁ ^ 4 * U.card) + β)) := by
  have a1 := FZ_transfer h hn hUV hU hD1 hD hd hQ hz
  have a2 := (abs_le.1 (TZ_transfer h hn.toNum hD1 hD hd hQ hz)).2
  have a3 := rank_zero h hn hU hV hD1 hD hd h0 h1 hc hc' t1 t2 hμ orth
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hn.LB.1
  have θ0 : 0 ≤ θ := (abs_nonneg _).trans t1
  have hβ := hz.hβ
  have q3 : √(2 * Q) ≤ 2 * D := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hQ (Real.sqrt_nonneg _) (by norm_num)
  set X := n2 U V fun w w' => rw' κ e 0 (FF r U V f κ e B L) w w' - rw' κ e 0 (zs d) w w'
  set Y := n2 U V fun w w' => (co f κ e B L w w' : ℝ) - rw' κ e 0 (zs d) w w'
  set YT' := n2 U V fun w w' => (co f κ e B L w w' : ℝ) - zs d (XT f κ e B L w w') (YT f κ e B L w w')
  set G := (r - 1) * |μ| + 4 * θ * D + (r - 1) * (64 * D ^ 2 / (p₁ ^ 4 * (min U.card V.card : ℕ))) with hG
  set g : ℝ := 1 / (p₁ ^ 4 * U.card)
  have g0 : 0 ≤ g := by positivity
  have X0 : 0 ≤ X := n2_nonneg _
  have Y0 : 0 ≤ Y := n2_nonneg _
  have X1 : X ≤ k' * Y + G := by
    have := mul_le_mul_of_nonneg_right hk Y0
    have := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2 * θ)
    rw [hG]; linarith
  set W := 2112 * D ^ 2 * (D + B) * β with hW
  have W0 : 0 ≤ W := by positivity
  have w1 : W ≤ 2112 * r ^ 2 * D ^ 2 * (D + B) * (g + β) := by
    have r1 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (by linarith)
    calc W = 1 * (2112 * D ^ 2 * (D + B)) * β := by rw [hW]; ring
      _ ≤ r ^ 2 * (2112 * D ^ 2 * (D + B)) * (g + β) := by gcongr; linarith
      _ = _ := by ring
  have E0 : 0 ≤ 40960 * r ^ 2 * D ^ 2 * (D + B) * (g + β) := by positivity
  refine (alg41 X0 X1 hk0 hk1 hs W0 E0 a1 a2).trans ?_
  have := mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ 1 + s)
  linarith

end Last
