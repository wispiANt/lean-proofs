module

public import OddHulls.C.Moved

/-! The moved star against the block words, for `k ≥ 9` and `n > k`. Everything is multiplied by `c`
and written in `s`, `K = ks`, `x = l/k`, `w = 1/cos t`. The quadratic terms in `m` agree. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check (cos_ang_pos)

/-- `c · movedStar`. -/
def starForm (s K x w c m : ℝ) : ℝ :=
  let H := 1 - s / 2 - s ^ 2 / 2; let Z := (1 - s ^ 2) * m - (1 + s / 2 - 3 / 2 * s ^ 2); let ν := w + s
  4 * K * ((1 - s ^ 2) * (w ^ 2 / 4 + s ^ 2 / 4) + c * (w / 2) * s) + H ^ 2 / (2 * K) + ν * Z + Z ^ 2 / (2 * K) + Z * ν / K +
    ν ^ 2 / (2 * K) + 2 * ν * H + 2 * H * x * (Z + ν) + H ^ 2 * (1 / (2 * x * K) + 2 * K * x ^ 2)

/-- `c · lowerBlock k (g+1) Q`, `m = k + g + 2Q`. -/
def blockForm (s K g m : ℝ) : ℝ :=
  (1 - s ^ 2) ^ 2 * m ^ 2 / (2 * K) + m * (1 - s ^ 2) * (s + 1 + (1 + g * s ^ 2) / K) + K - K * (1 - s ^ 2) / 2 - g * (1 - s ^ 2) * s -
    g * (g + 1) * (1 - s ^ 2) / K + (1 - s ^ 2) ^ 2 * g ^ 2 / (2 * K) + K * s + g * s ^ 2 -
    8 * K * (1 - s ^ 2) ^ 3 / (3 * (3 - 4 * s ^ 2))

theorem star_alg {s c K x w k l m r α b T q η S : ℝ} (hs : 0 < s) (hc : 0 < c) (hK : 0 < K) (hx : 0 < x) (h2 : c ^ 2 = 1 - s ^ 2)
    (hk : k = K / s) (hl : l = x * k) (hr : r = w / 2) (hα : α = c / s / (2 * k)) (hb : b = (2 * r + s) / (k * s)) (hT : T = k * (s / c))
    (hη : c * η = 1 - s / 2 - s ^ 2 / 2) (hq : c * q = (1 - s ^ 2) * m - (1 + s / 2 - 3 / 2 * s ^ 2)) (hS : S = 2 * s * c) :
    c * ((2 * k * S * (r ^ 2 + (s / 2) ^ 2) + 8 * k * s * r * (s / 2)) + α * η ^ 2 +
      ((2 * r + s) * q + α * q ^ 2 + q * b + T * b ^ 2 / 2) + 2 * ((2 * r + s) * η + η * c * ((q + T * b) * l / k) +
      (η * c) ^ 2 / 2 * (1 / (l * S) + 2 * T * (l / k) ^ 2))) = starForm s K x w c m := by
  have hk0 : 0 < k := by rw [hk]; positivity
  have e1 : l / k = x := by rw [hl]; field_simp
  have e2 : ∀ y : ℝ, y * l / k = y * x := fun y => by rw [mul_div_assoc, e1]
  have e3 : k * s = K := by rw [hk]; field_simp
  have e4 : α = c / (2 * K) := by rw [hα, ← e3]; field_simp
  have e5 : T = K / c := by rw [hT, ← e3]; field_simp
  have e6 : l * S = 2 * x * K * c := by rw [hl, hS, ← e3]; ring
  rw [e2, e1, e4, hb, e3, e5, e6, starForm]
  rw [← hη, ← hq, hS, hr, show 2 * k * (2 * s * c) = 4 * K * c by rw [← e3]; ring, show 8 * k * s = 8 * K by rw [← e3]; ring]
  have : (1 - s ^ 2) * (w ^ 2 / 4 + s ^ 2 / 4) = c ^ 2 * (w ^ 2 / 4 + s ^ 2 / 4) := by rw [h2]
  rw [this]
  field_simp
  ring

theorem block_alg {s c K g m k Q α C S T : ℝ} (hs : 0 < s) (hs' : s ^ 2 < 1 / 2) (hc : 0 < c) (hK : 0 < K) (h2 : c ^ 2 = 1 - s ^ 2)
    (hk : k = K / s) (hα : α = c / s / (2 * k)) (hT : T = k * (s / c)) (hC : C = 1 - 2 * s ^ 2) (hS : S = 2 * s * c) (hm : m = k + g + 2 * Q) :
    c * (T + (k / 2 + (g + 1)) * c / s + 2 * c * Q / s + 2 * (g + 1) * c * Q / (k * s) + 4 * c ^ 2 * α * Q ^ 2 -
      4 * c ^ 4 * k * S / (3 * (1 + 2 * C)) + (k + (g + 1) - 1) / c + 2 * c * Q) = blockForm s K g m := by
  have hk0 : 0 < k := by rw [hk]; positivity
  have e4 : α = c / (2 * K) := by rw [hα, hk]; field_simp
  have e5 : T = K / c := by rw [hT, hk]; field_simp
  have h3 : 3 - 4 * s ^ 2 ≠ 0 := by linarith
  have eQ : Q = (m - K / s - g) / 2 := by rw [hm, hk]; ring
  have e : c * (T + (k / 2 + (g + 1)) * c / s + 2 * c * Q / s + 2 * (g + 1) * c * Q / (k * s) + 4 * c ^ 2 * α * Q ^ 2 -
      4 * c ^ 4 * k * S / (3 * (1 + 2 * C)) + (k + (g + 1) - 1) / c + 2 * c * Q) =
      K + (k / 2 + (g + 1)) * c ^ 2 / s + 2 * c ^ 2 * Q / s + 2 * (g + 1) * c ^ 2 * Q / K + 2 * (c ^ 2) ^ 2 * Q ^ 2 / K -
        8 * K * (c ^ 2) ^ 3 / (3 * (3 - 4 * s ^ 2)) + (k + g) + 2 * c ^ 2 * Q := by
    rw [e4, e5, hS, hC, show 1 + 2 * (1 - 2 * s ^ 2) = 3 - 4 * s ^ 2 by ring, hk]
    field_simp
    ring
  rw [e, h2, eQ, hk, blockForm]
  field_simp
  ring

/-- Lower bounds of the slope and of the rest, at the largest `s`. -/
def slope (S x : ℝ) : ℝ := (1 - S ^ 2) * (6366 / 10000 * (1 - S / 2 - 364 / 100 * S ^ 2) - 214 / 100 * S ^ 2 - 2 * x)
def rest (S x g : ℝ) : ℝ := 15708 / 10000 * (25 / 18 + S + 45 / 10 * S ^ 2 + 428 / 100 * S ^ 3) + g * (S + 96 / 100) + 42 / 100 * S ^ 2 + 1 +
  114 / 100 * S ^ 2 + 228 / 100 * x * S + 32 / 100 * (1 + 1 / x) + 31416 / 10000 * x ^ 2

section
variable {s p S x w u K c g H E : ℝ}

theorem slope_le (hs : 0 ≤ s) (hS : s ≤ S) (hS' : S ≤ 1746 / 10000) (p0 : 0 ≤ p) (p1 : p ≤ S ^ 2) (u1 : 6366 / 10000 ≤ u)
    (hx : 0 ≤ x) (w2 : w ≤ 1 + 214 / 100 * p) (hg : 0 ≤ g) (h0 : 0 ≤ slope S x) :
    slope S x ≤ (1 - p) * (s + 1 + (1 + g * p) * u + (1 + s / 2 - 3 / 2 * p) * u - (w + s) - (w + s) * u - 2 * (1 - s / 2 - p / 2) * x) := by
  have S2 : S ^ 2 ≤ 305 / 10000 := by nlinarith
  have a1 : 6366 / 10000 * (1 - s / 2 - 364 / 100 * p) ≤ u * (1 - s / 2 - 364 / 100 * p) :=
    mul_le_mul_of_nonneg_right u1 (by linarith)
  have t1 : 0 ≤ u * (g * p) := mul_nonneg (by linarith) (mul_nonneg hg p0)
  have t2 : 0 ≤ u * (1 + 214 / 100 * p - w) := mul_nonneg (by linarith) (by linarith)
  have a3 : 0 ≤ x * (s / 2 + p / 2) := by positivity
  have a4 : 6366 / 10000 * (1 - S / 2 - 364 / 100 * S ^ 2) - 214 / 100 * S ^ 2 - 2 * x ≤
      s + 1 + (1 + g * p) * u + (1 + s / 2 - 3 / 2 * p) * u - (w + s) - (w + s) * u - 2 * (1 - s / 2 - p / 2) * x := by linarith
  have a5 : 0 ≤ 6366 / 10000 * (1 - S / 2 - 364 / 100 * S ^ 2) - 214 / 100 * S ^ 2 - 2 * x :=
    nonneg_of_mul_nonneg_right h0 (by linarith)
  exact mul_le_mul (by linarith) a4 a5 (by linarith)

theorem disc_le (hs : 0 ≤ s) (hs' : s ≤ 1746 / 10000) (p0 : 0 ≤ p) (p1 : p ≤ 305 / 10000) (hc : 0 ≤ c) (hc' : c ≤ 1) (w1 : 1 ≤ w)
    (w2 : w ≤ 1 + 214 / 100 * p) :
    4 * ((1 - p) * (w ^ 2 / 4 + p / 4) + c * (w / 2) * s) ≤ 1 + 45 / 10 * p + 2 * s + 428 / 100 * (s * p) := by
  have t1 : w ^ 2 ≤ (1 + 214 / 100 * p) ^ 2 := pow_le_pow_left₀ (by linarith) w2 2
  have t2 : (1 - p) * (w ^ 2 + p) ≤ 1 + 45 / 10 * p := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add t1 (le_refl p)) (by linarith : 0 ≤ 1 - p)
    have h2 : 0 ≤ p * p := mul_nonneg p0 p0
    have h3 : 0 ≤ p * (305 / 10000 - p) := mul_nonneg p0 (by linarith)
    have h4 : 0 ≤ p * (p * p) := mul_nonneg p0 h2
    linarith
  have t3 : c * w * s ≤ (1 + 214 / 100 * p) * s :=
    mul_le_mul_of_nonneg_right ((mul_le_mul hc' w2 (by linarith) zero_le_one).trans (one_mul _).le) hs
  linarith

theorem mid_le (hs : 0 ≤ s) (hS : s ≤ S) (hs' : s ≤ 1746 / 10000) (p0 : 0 ≤ p) (p1 : p ≤ S ^ 2) (p2 : p ≤ 305 / 10000) (hp : p = s ^ 2)
    (w2 : w ≤ 1 + 214 / 100 * p) : (w + s) * (1 - 3 / 2 * s + p / 2) ≤ 1 + 114 / 100 * S ^ 2 := by
  have h1 : (w + s) * (1 - 3 / 2 * s + p / 2) ≤ (1 + s + 214 / 100 * p) * (1 - 3 / 2 * s + p / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : 0 ≤ s * p := mul_nonneg hs p0
  have h3 : p * p ≤ 1 / 4 * p := by nlinarith
  have h4 : (1 + s + 214 / 100 * p) * (1 - 3 / 2 * s + p / 2) = 1 - s / 2 + 264 / 100 * p - 3 / 2 * s ^ 2 - 271 / 100 * (s * p) + 107 / 100 * (p * p) := by ring
  rw [h4, ← hp] at h1
  have h5 : p ≤ 1746 / 10000 * s := by rw [hp]; nlinarith
  linarith

theorem square_le (H0 : 0 ≤ H) (H1 : H ≤ 1) (u0 : 0 ≤ u) (u2 : u ≤ 64 / 100) (hK : 0 ≤ K) (hK' : K ≤ 15708 / 10000) (hx : 0 < x) :
    H ^ 2 * (u / 2 + 1 / x * u / 2 + 2 * K * x ^ 2) ≤ 32 / 100 * (1 + 1 / x) + 31416 / 10000 * x ^ 2 := by
  have hx1 : 0 < 1 / x := by positivity
  have q1 : 1 / x * u ≤ 1 / x * (64 / 100) := mul_le_mul_of_nonneg_left u2 hx1.le
  have q2 : K * x ^ 2 ≤ 15708 / 10000 * x ^ 2 := mul_le_mul_of_nonneg_right hK' (sq_nonneg x)
  have q3 : 0 ≤ u / 2 + 1 / x * u / 2 + 2 * K * x ^ 2 := by positivity
  refine (mul_le_of_le_one_left q3 (pow_le_one₀ H0 H1)).trans ?_
  linarith

theorem base_le (hg : g = 0 ∨ g = 1) (hs : 0 ≤ s) (hS : s ≤ S) (p0 : 0 ≤ p) (p1 : p ≤ 1) (u0 : 0 ≤ u) (u2 : u ≤ 64 / 100) :
    g * (1 - p) * s + g * (g + 1) * (1 - p) * u - (1 - p) ^ 2 * g ^ 2 * u / 2 ≤ g * (S + 96 / 100) := by
  rcases hg with rfl | rfl
  · simp
  · have t1 : (1 - p) * s ≤ S := (mul_le_of_le_one_left hs (by linarith)).trans hS
    have t2 : 0 ≤ u * (1 - (1 - p)) := mul_nonneg u0 (by linarith)
    have t3 : (2 * (1 - p) - (1 - p) ^ 2 / 2) * u ≤ 3 / 2 * u := mul_le_mul_of_nonneg_right (by nlinarith) u0
    linarith
end

theorem block_core {s S K x w c m m₀ g : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) (hS' : S ≤ 1746 / 10000) (hK : 15625 / 10000 ≤ K)
    (hK' : K ≤ 15708 / 10000) (hx : 0 < x) (hw : w * (1 - 2 * s ^ 2) = 1) (hc : 0 ≤ c) (hc' : c ≤ 1) (hg : g = 0 ∨ g = 1)
    (hm0 : 0 ≤ m₀) (hm : m₀ ≤ m) (h0 : 0 ≤ slope S x) (h : rest S x g < m₀ * slope S x) :
    starForm s K x w c m < blockForm s K g m := by
  have hK0 : 0 < K := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / K := ⟨_, rfl⟩
  have u1 : 6366 / 10000 ≤ u := by rw [hu, le_div_iff₀ hK0]; linarith
  have u2 : u ≤ 64 / 100 := by rw [hu, div_le_iff₀ hK0]; linarith
  have u0 : 0 ≤ u := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = s ^ 2 := ⟨_, rfl⟩
  have hs' : s ≤ 1746 / 10000 := hS.trans hS'
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have p1 : p ≤ S ^ 2 := by rw [hp]; exact pow_le_pow_left₀ hs hS 2
  have p2 : p ≤ 305 / 10000 := by rw [hp]; nlinarith
  have p4 : s * p ≤ S ^ 3 := by rw [hp, ← pow_succ']; exact pow_le_pow_left₀ hs hS 3
  rw [← hp] at hw
  have w1 : 1 ≤ w := by nlinarith
  have w2 : w ≤ 1 + 214 / 100 * p := by nlinarith
  have A := slope_le hs hS hS' p0 p1 u1 hx.le w2 (by rcases hg with rfl | rfl <;> norm_num : 0 ≤ g) h0
  set H := 1 - s / 2 - p / 2 with hH
  set E := 1 + s / 2 - 3 / 2 * p with hE
  have H0 : 0 ≤ H := by linarith
  have H1 : H ≤ 1 := by linarith
  have b1 : 8 * K * (1 - p) ^ 3 / (3 * (3 - 4 * p)) ≤ 8 / 9 * K := by
    rw [div_le_iff₀ (by linarith)]
    have : 3 * (1 - p) ^ 3 ≤ 3 - 4 * p := by nlinarith only [p0, p2, mul_nonneg p0 p0, mul_nonneg p0 (mul_nonneg p0 p0)]
    linarith [mul_le_mul_of_nonneg_left this hK0.le]
  have b2 := mul_le_mul_of_nonneg_left (disc_le hs hs' p0 p2 hc hc' w1 w2) hK0.le
  have v1 : 0 ≤ w + s - E := by linarith
  have p3 : p ≤ 1746 / 10000 * s := by rw [hp, pow_two]; exact mul_le_mul_of_nonneg_right hs' hs
  have v2 : w + s - E ≤ 114 / 100 * s := by linarith
  have b3 : (w + s - E) ^ 2 * u / 2 ≤ 42 / 100 * S ^ 2 := by
    have h1 : (w + s - E) ^ 2 ≤ (114 / 100 * S) ^ 2 := pow_le_pow_left₀ v1 (by linarith) 2
    have h2 := mul_le_mul h1 u2 u0 (sq_nonneg _)
    linarith [sq_nonneg S]
  have b4 : (w + s) * (2 * H - E) ≤ 1 + 114 / 100 * S ^ 2 := by
    rw [show 2 * H - E = 1 - 3 / 2 * s + p / 2 by rw [hH, hE]; ring]
    exact mid_le hs hS hs' p0 p1 p2 hp w2
  have b5 : 2 * H * x * (w + s - E) ≤ 228 / 100 * x * S := by
    have h1 : H * (w + s - E) ≤ 1 * (114 / 100 * S) := mul_le_mul H1 (by linarith) v1 zero_le_one
    linarith [mul_le_mul_of_nonneg_left h1 hx.le]
  have b6 := square_le H0 H1 u0 u2 hK0.le hK' hx
  have b7 := base_le hg hs hS p0 (by linarith) u0 u2
  have b8 : K * (25 / 18 + s + 45 / 10 * p + 428 / 100 * (s * p)) ≤ 15708 / 10000 * (25 / 18 + S + 45 / 10 * S ^ 2 + 428 / 100 * S ^ 3) :=
    mul_le_mul hK' (by linarith) (by positivity) (by norm_num)
  have hgp : 0 ≤ g * p := by rcases hg with rfl | rfl <;> linarith
  have hKp : 0 ≤ K * p := by positivity
  have hmA := mul_le_mul hm A h0 (hm0.trans hm)
  have key : blockForm s K g m - starForm s K x w c m =
      m * ((1 - p) * (s + 1 + (1 + g * p) * u + E * u - (w + s) - (w + s) * u - 2 * H * x)) +
      (K * (1 + p) / 2 + K * s - 8 * K * (1 - p) ^ 3 / (3 * (3 - 4 * p)) - K * (4 * ((1 - p) * (w ^ 2 / 4 + p / 4) + c * (w / 2) * s)) + g * p -
        (g * (1 - p) * s + g * (g + 1) * (1 - p) * u - (1 - p) ^ 2 * g ^ 2 * u / 2) - (w + s - E) ^ 2 * u / 2 - (w + s) * (2 * H - E) -
        2 * H * x * (w + s - E) - H ^ 2 * (u / 2 + 1 / x * u / 2 + 2 * K * x ^ 2)) := by
    rw [blockForm, starForm, hu, hH, hE, hp]
    field_simp
    ring
  have : 0 < blockForm s K g m - starForm s K x w c m := by
    rw [key]
    unfold rest at h
    linarith
  linarith

theorem slope_rest {S x m₀ : ℝ} (hx : 5 / 100 ≤ x) (hx' : x ≤ 1112 / 10000)
    (h : S = 1746 / 10000 ∧ m₀ = 39 ∨ S = 507 / 10000 ∧ m₀ = 31) {g : ℝ} (hg : g = 0 ∨ g = 1) :
    0 ≤ slope S x ∧ rest S x g < m₀ * slope S x := by
  have h1 : 1 / x ≤ (1612 / 10000 - x) / (556 / 100000) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx')]
  have h2 : x ^ 2 ≤ 1612 / 10000 * x - 556 / 100000 := by nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx')]
  unfold slope rest
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg with rfl | rfl <;> constructor <;> norm_num <;> norm_num at h1 <;> linarith

/-- Facts about the constants, for `k ≥ 9`. -/
theorem consts {k : ℕ} (hk : 9 ≤ k) : 15625 / 10000 ≤ k * si k ∧ k * si k ≤ 15708 / 10000 ∧ si k ≤ 1746 / 10000 ∧
    (31 ≤ k → si k ≤ 507 / 10000) := by
  have hk0 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨p1, p2⟩ := EvenHulls.Triangle.Approx.pi_bounds
  have ht : k * (ang k / 2) = π / 2 := by rw [← mul_ang (by omega : 5 ≤ k)]; ring
  have t0 : 0 < ang k / 2 := by linarith [ang_pos (by omega : 5 ≤ k)]
  have t1 : ang k / 2 ≤ 17454 / 100000 := by nlinarith
  have h1 : si k ≤ ang k / 2 := (sin_lt t0).le
  have h2 : ang k / 2 - (ang k / 2) ^ 3 / 6 ≤ si k := (sin_gt_sub_cube t0).le
  refine ⟨?_, by nlinarith, by linarith, fun h => ?_⟩
  · have h3 : (ang k / 2) ^ 2 ≤ (17454 / 100000) ^ 2 := pow_le_pow_left₀ t0.le t1 2
    have h4 : (ang k / 2) * (1 - (17454 / 100000) ^ 2 / 6) ≤ si k := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ k)
    rw [← mul_assoc, ht] at h5
    linarith
  · have : (31 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

theorem star_eq {k m l : ℕ} (hk : 9 ≤ k) (hl : 1 ≤ l) :
    co k * movedStar k m l = starForm (si k) (k * si k) (l / k) (2 * rad k) (co k) m := by
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h2 : co k ^ 2 = 1 - si k ^ 2 := by linarith [si_co (k := k)]
  have hη : co k * eta k = 1 - si k / 2 - si k ^ 2 / 2 := by
    unfold eta leafMass; rw [show co k * ((1 - si k) / (2 * co k) + co k / 2) = (1 - si k) / 2 + co k ^ 2 / 2 by field_simp, h2]; ring
  have hq : co k * (total' k m - eta k) = (1 - si k ^ 2) * m - (1 + si k / 2 - 3 / 2 * si k ^ 2) := by
    rw [mul_sub, hη]; unfold total'
    rw [show co k * (co k * m - si k * (1 - si k) / co k) = co k ^ 2 * m - si k * (1 - si k) by field_simp, h2]; ring
  exact star_alg hs hc (by positivity) (by positivity) h2 (by field_simp) (by field_simp) (by ring)
    rfl rfl (by rw [tan_eq_sin_div_cos]; rfl) hη hq sin_ang

theorem block_le {k f Q : ℕ} (hk : 9 ≤ k) : blockForm (si k) (k * si k) f (k + f + 2 * Q : ℕ) ≤ co k * lowerBlock k (f + 1) Q := by
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : co k ^ 2 = 1 - si k ^ 2 := by linarith [si_co (k := k)]
  have hC : cos (ang k) = 1 - 2 * si k ^ 2 := by
    rw [show ang k = 2 * (ang k / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
  have h1746 := (consts hk).2.2.1
  have hs2 : si k ^ 2 < 1 / 2 := by nlinarith
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have := block_alg (Q := Q) (g := f) (m := (k + f + 2 * Q : ℕ)) (α := alpha k) (T := k * (si k / co k)) (S := sin (ang k)) (C := cos (ang k))
    hs hs2 hc (by positivity : 0 < k * si k) h2 (by field_simp) rfl rfl hC sin_ang (by push_cast; ring)
  rw [← this]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  unfold lowerBlock
  rw [show tan (ang k / 2) = si k / co k by rw [tan_eq_sin_div_cos]; rfl]
  dsimp only
  push_cast
  have hT : 0 ≤ 4 * co k ^ 4 * k * sin (ang k) / (3 * (1 + 2 * cos (ang k))) := by
    have := cos_ang_pos hk5; positivity
  split_ifs with h
  · linarith
  · linarith

/-- The moved star loses against the block words. -/
theorem star_lt_block {k m l f Q : ℕ} (hk : 9 ≤ k) (hf : f ≤ 1) (hm : m = k + f + 2 * Q) (hl : 1 ≤ l) (h1 : 5 * k ≤ 100 * l)
    (h2 : 10000 * l ≤ 1112 * k) (h : 39 ≤ m ∨ 31 ≤ k) : movedStar k m l < lowerBlock k (f + 1) Q := by
  have hk5 : 5 ≤ k := by omega
  have hs := si_pos hk5; have hc := co_pos hk5
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨c1, c2, c3, c4⟩ := consts hk
  have hg : (f : ℝ) = 0 ∨ (f : ℝ) = 1 := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hf with rfl | rfl <;> simp
  have x1 : 5 / 100 ≤ (l : ℝ) / k := by
    rw [le_div_iff₀ hk0]; have : (5 : ℝ) * k ≤ 100 * l := by exact_mod_cast h1
    linarith
  have x2 : (l : ℝ) / k ≤ 1112 / 10000 := by
    rw [div_le_iff₀ hk0]; have : (10000 : ℝ) * l ≤ 1112 * k := by exact_mod_cast h2
    linarith
  have hw : 2 * rad k * (1 - 2 * si k ^ 2) = 1 := by
    have hC : cos (ang k) = 1 - 2 * si k ^ 2 := by
      rw [show ang k = 2 * (ang k / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
    rw [← hC]; have := (cos_ang_pos hk5).ne'; unfold rad; field_simp
  have key : starForm (si k) (k * si k) (l / k) (2 * rad k) (co k) m < blockForm (si k) (k * si k) f m := by
    rcases h with h | h
    · obtain ⟨a, b⟩ := slope_rest x1 x2 (.inl ⟨rfl, rfl⟩) hg
      exact block_core hs.le c3 (by norm_num) c1 c2 (by linarith) hw hc.le (cos_le_one _) hg (by norm_num) (by exact_mod_cast h) a b
    · obtain ⟨a, b⟩ := slope_rest x1 x2 (.inr ⟨rfl, rfl⟩) hg
      exact block_core hs.le (c4 h) (by norm_num) c1 c2 (by linarith) hw hc.le (cos_le_one _) hg (by norm_num)
        (by exact_mod_cast (by omega : 31 ≤ m)) a b
  rw [← star_eq hk hl] at key
  have := key.trans_le (hm ▸ block_le (f := f) (Q := Q) hk)
  exact lt_of_mul_lt_mul_left this hc.le

end OddHulls.C
