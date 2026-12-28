module

public import FixedProof.LargeT.Ratio
public import FixedProof.LargeT.Low

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j K : ℕ} {ρ a b w : ℝ}

theorem layer_rec (hm : m ≤ n) (hj : j + 1 ≤ d) (hjm : j ≤ m) (hd : d - (j + 1) ≤ n - m) :
    ((layer n d m (j+1)).card : ℝ) * ((j + 1) * (n - m - d + j + 1)) = (layer n d m j).card * ((m - j) * (d - j)) := by
  rw [card_layer hm hj, card_layer hm (by omega)]
  have h1 := Nat.choose_succ_right_eq m j
  have h2 := Nat.choose_succ_right_eq (n - m) (d - (j+1))
  rw [show d - (j+1) + 1 = d - j by omega] at h2
  have h1 : (m.choose (j+1) : ℝ) * (j + 1) = m.choose j * (m - j) := by
    rw [← Nat.cast_sub hjm]; exact_mod_cast h1
  have h2 : ((n-m).choose (d-j) : ℝ) * (d - j) = (n-m).choose (d-(j+1)) * (n - m - d + j + 1) := by
    have e1 : ((d - j : ℕ) : ℝ) = d - j := Nat.cast_sub (by omega)
    have e2 : ((n - m - (d - (j+1)) : ℕ) : ℝ) = n - m - d + j + 1 := by
      rw [Nat.cast_sub hd, Nat.cast_sub hm, Nat.cast_sub hj]; push_cast; ring
    rw [← e1, ← e2]; exact_mod_cast h2
  push_cast
  linear_combination ((n-m).choose (d-(j+1)) : ℝ) * (n - m - d + j + 1) * h1 - (m.choose j : ℝ) * (m - j) * h2

theorem quot_near {A B A' B' x y x' y' e Z W W' : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1 / 8) (hZ : 0 < Z)
    (A0 : 0 < A) (B0 : 0 < B) (A0' : 0 < A') (B0' : 0 < B') (h : A * B = Z * (A' * B'))
    (hx : |x - A| ≤ e * A) (hy : |y - B| ≤ e * B) (hx' : |x' - A'| ≤ e * A') (hy' : |y' - B'| ≤ e * B')
    (hW : 0 ≤ W) (hr : W' * (x' * y') = W * (x * y)) :
    Z * (1 - 4 * e) * W ≤ W' ∧ W' ≤ Z * (1 + 8 * e) * W := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx; obtain ⟨y1, y2⟩ := abs_le.mp hy
  obtain ⟨x3, x4⟩ := abs_le.mp hx'; obtain ⟨y3, y4⟩ := abs_le.mp hy'
  have k1 : (1 - e) ^ 2 * (A * B) ≤ x * y := by
    calc _ = ((1 - e) * A) * ((1 - e) * B) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (mul_nonneg (by linarith) B0.le) (by nlinarith)
  have k2 : x * y ≤ (1 + e) ^ 2 * (A * B) := by
    calc _ ≤ ((1 + e) * A) * ((1 + e) * B) :=
          mul_le_mul (by linarith) (by linarith) (by nlinarith) (by positivity)
      _ = _ := by ring
  have k3 : (1 - e) ^ 2 * (A' * B') ≤ x' * y' := by
    calc _ = ((1 - e) * A') * ((1 - e) * B') := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (mul_nonneg (by linarith) B0'.le) (by nlinarith)
  have k4 : x' * y' ≤ (1 + e) ^ 2 * (A' * B') := by
    calc _ ≤ ((1 + e) * A') * ((1 + e) * B') :=
          mul_le_mul (by linarith) (by linarith) (by nlinarith) (by positivity)
      _ = _ := by ring
  have P0 : 0 < A' * B' := by positivity
  have e2 : 0 < (1 - e) ^ 2 := by apply pow_pos; linarith
  have Q0 : 0 < x' * y' := lt_of_lt_of_le (by positivity) k3
  constructor
  · refine le_of_mul_le_mul_right ?_ Q0
    rw [hr]
    calc Z * (1 - 4 * e) * W * (x' * y') ≤ Z * (1 - 4 * e) * W * ((1 + e) ^ 2 * (A' * B')) :=
          mul_le_mul_of_nonneg_left k4 (mul_nonneg (mul_nonneg hZ.le (by linarith)) hW)
      _ = ((1 - 4 * e) * (1 + e) ^ 2) * (W * (A * B)) := by rw [h]; ring
      _ ≤ (1 - e) ^ 2 * (W * (A * B)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg e0 e0, mul_nonneg (mul_nonneg e0 e0) e0]
      _ = W * ((1 - e) ^ 2 * (A * B)) := by ring
      _ ≤ _ := by gcongr
  · refine le_of_mul_le_mul_right ?_ Q0
    rw [hr]
    calc W * (x * y) ≤ W * ((1 + e) ^ 2 * (A * B)) := by gcongr
      _ = (1 + e) ^ 2 * (W * Z * (A' * B')) := by rw [h]; ring
      _ ≤ ((1 + 8 * e) * (1 - e) ^ 2) * (W * Z * (A' * B')) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg e0 (by linarith : 0 ≤ 1 / 8 - e), mul_nonneg (mul_nonneg e0 e0) e0]
      _ = Z * (1 + 8 * e) * W * ((1 - e) ^ 2 * (A' * B')) := by ring
      _ ≤ _ := by gcongr

theorem Par.a1' (P : Par r c n t d ρ a b w) : c ≤ 1 - a := by linarith [P.a1]

/-- consecutive layers have ratio about `Z = ρ^r` -/
theorem ratio_near (P : Par r c n t d ρ a b w) {κ : ℝ} (hκ : 0 < κ) (hκ1 : 24 / c ^ 2 * κ ≤ 1) (ht : 1 ≤ κ * t)
    (hm : |(m:ℝ) - w| ≤ κ * t) (hj : |(j:ℝ) - a * w| ≤ κ * t) :
    m ≤ n ∧ j + 1 ≤ d ∧ (0:ℝ) < (layer n d m j).card ∧
    ρ ^ r * (1 - 24 / c ^ 2 * κ) * (layer n d m j).card ≤ (layer n d m (j+1)).card ∧
    ((layer n d m (j+1)).card : ℝ) ≤ ρ ^ r * (1 + 24 / c ^ 2 * κ) * (layer n d m j).card := by
  have c0 := P.c0; have c1 := P.c1
  have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have a0 := P.a0; have b0 := P.b0; have b1 := P.b1; have w0 := P.w0; have bhi := P.bhi
  have a1 := P.a1'; have bc := P.bc; have alo := P.alo
  have tw := P.tw; have tn := P.tn; have nw := P.nw
  have wd := P.wd
  have cn : c * t ≤ n - w := le_trans (by gcongr) nw
  have nw0 : 0 < n - w := lt_of_lt_of_le (by positivity) cn
  have hZ : 0 < ρ ^ r := pow_pos (by linarith [P.rho1]) _
  obtain ⟨e, he⟩ : ∃ e, e = 3 / c ^ 2 * κ := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e8 : 24 / c ^ 2 * κ = 8 * e := by rw [he]; ring
  rw [e8] at hκ1 ⊢
  have big : ∀ X : ℝ, c * (c * t) ≤ X → 3 * (κ * t) ≤ e * X := fun X hX => by
    calc 3 * (κ * t) = e * (c * (c * t)) := by rw [he]; field_simp
      _ ≤ _ := by gcongr
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  obtain ⟨j1, j2⟩ := abs_le.mp hj
  have cct : c * (c * t) ≤ c * t := mul_le_of_le_one_left (by positivity) c1.le
  have A1 : c * (c * t) ≤ (1 - a) * w := cct.trans (mul_le_mul a1 tw ht0.le (by linarith))
  have B1 : c * (c * t) ≤ b * (n - w) := mul_le_mul bc cn (by positivity) b0.le
  have A2 : c * (c * t) ≤ a * w := cct.trans (mul_le_mul alo tw ht0.le a0.le)
  have B2 : c * (c * t) ≤ (1 - b) * (n - w) := mul_le_mul (by linarith) cn (by positivity) (by linarith)
  have p0 : 0 < c * (c * t) := by positivity
  have hid : ((1 - a) * w) * (b * (n - w)) = ρ ^ r * ((a * w) * ((1 - b) * (n - w))) := by
    have := P.ratio
    calc _ = (b * (1 - a)) * (w * (n - w)) := by ring
      _ = _ := by rw [this]; ring
  have x1 : |((m:ℝ) - j) - (1 - a) * w| ≤ e * ((1 - a) * w) := (abs_le.mpr ⟨by linarith, by linarith⟩).trans (big _ A1)
  have x2 : |((d:ℝ) - j) - b * (n - w)| ≤ e * (b * (n - w)) := (abs_le.mpr ⟨by linarith, by linarith⟩).trans (big _ B1)
  have x3 : |((j:ℝ) + 1) - a * w| ≤ e * (a * w) := (abs_le.mpr ⟨by linarith, by linarith⟩).trans (big _ A2)
  have x4 : |((n:ℝ) - m - d + j + 1) - (1 - b) * (n - w)| ≤ e * ((1 - b) * (n - w)) :=
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans (big _ B2)
  have half : ∀ X : ℝ, c * (c * t) ≤ X → e * X ≤ 1 / 8 * X := fun X hX => by
    have : 0 < X := by linarith
    gcongr; linarith
  have h1 := half _ A1; have h2 := half _ B1; have h3 := half _ B2
  have hmn : m ≤ n := by
    have g1 := big _ B1; have : b * (n - w) ≤ 1 * (n - w) := by gcongr
    have : (m:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hjm : j ≤ m := by
    have : (j:ℝ) ≤ m := by linarith [(abs_le.mp x1).1]
    exact_mod_cast this
  have hjd : j < d := by
    have : (j:ℝ) < d := by linarith [(abs_le.mp x2).1]
    exact_mod_cast this
  have hdn : d < n - m + j + 1 := by
    have : (d:ℝ) < n - m + j + 1 := by linarith [(abs_le.mp x4).1]
    have : ((d + m : ℕ) : ℝ) < ((n + j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : d + m < n + j + 1 := by exact_mod_cast this
    omega
  refine ⟨hmn, hjd, ?_, ?_⟩
  · rw [card_layer hmn (by omega)]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hjm) (Nat.choose_pos (by omega))
  · have h := quot_near e0 (by linarith) hZ (by linarith) (by linarith) (by linarith) (by linarith) hid x1 x2 x3 x4
      (Nat.cast_nonneg (layer n d m j).card) (layer_rec hmn hjd hjm (by omega))
    refine ⟨le_trans ?_ h.1, h.2⟩
    gcongr; linarith

/-- geometric comparison of a ball with its top layer -/
theorem geo {g W : ℕ → ℝ} {μ ν : ℝ} {K H : ℕ} (hH : H ≤ K) (hg0 : g 0 = W 0) (hg : ∀ j, g (j+1) = g j + W (j+1))
    (hW : ∀ j, 0 ≤ W j) (hμ : 0 ≤ μ) (hν1 : ν ≤ 1)
    (h1 : ∀ j < K, W j ≤ μ * W (j+1)) (h2 : ∀ j < K, K - H ≤ j → ν * W (j+1) ≤ W j) :
    (1 - μ) * g K ≤ W K ∧ W K ≤ (1 - ν + μ ^ H) * g K := by
  have g0 : ∀ j, 0 ≤ g j := fun j => by
    induction j with
    | zero => rw [hg0]; exact hW 0
    | succ j ih => rw [hg]; have := hW (j+1); linarith
  have a1 : ∀ j ≤ K, g j ≤ μ * g j + W j := fun j => by
    induction j with
    | zero => intro _; rw [hg0]; have := mul_nonneg hμ (hW 0); linarith
    | succ j ih =>
      intro hj
      have := ih (by omega); have := h1 j (by omega)
      rw [hg]; linarith
  have a2 : ∀ j < K, g j ≤ μ * g (j+1) := fun j hj => by
    have := a1 j hj.le; have := h1 j hj; rw [hg]; linarith
  have a3 : ∀ i, i ≤ K → g (K - i) ≤ μ ^ i * g K := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have := a2 (K - (i+1)) (by omega)
      rw [show K - (i+1) + 1 = K - i by omega] at this
      calc _ ≤ μ * g (K - i) := this
        _ ≤ μ * (μ ^ i * g K) := by gcongr; exact ih (by omega)
        _ = _ := by ring
  have a4 : ∀ i, K - H + i ≤ K → ν * (g (K - H + i) - g (K - H)) + W (K - H + i) ≤ g (K - H + i) := fun i => by
    induction i with
    | zero =>
      intro _; simp only [add_zero, sub_self, mul_zero, zero_add]
      cases K - H with
      | zero => rw [hg0]
      | succ e => rw [hg]; linarith [g0 e]
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := h2 (K - H + i) (by omega) (by omega)
      rw [← add_assoc, hg]; linarith
  have h3 := a1 K le_rfl
  have h4 := a4 H (by omega)
  rw [show K - H + H = K by omega] at h4
  have h5 := a3 H hH
  have h6 : ν * g (K - H) ≤ 1 * (μ ^ H * g K) := mul_le_mul hν1 h5 (g0 _) (by norm_num)
  constructor <;> linarith

end LargeT
