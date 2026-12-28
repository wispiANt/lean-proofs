module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset
namespace Corner
variable {ι : Type*} [Fintype ι]

/-- the exact algebra of the rule: `∑ (π l + e H) = p + R E H̄ - α ∑ (e - E)²`, `R` the number of rows -/
theorem rule_sum (l H : ι → ℝ) {R p E Hb b : ℝ} (hR : ∑ _i : ι, (1:ℝ) = R) (hp : ∑ i, l i = R * p) (hE : E = 1 - p)
    (hH : ∑ i, H i = R * Hb) (hR0 : R ≠ 0) :
    ∑ i, ((1 / R + (H i - Hb) + b * ((1 - l i) - E)) * l i + (1 - l i) * H i) =
      p + R * E * Hb - b * ∑ i, ((1 - l i) - E) ^ 2 := by
  have h2 : ∑ i, ((1 - l i) - E) ^ 2 = -∑ i, ((1 - l i) - E) * l i := by
    have : ∑ i, (((1 - l i) - E) ^ 2 + ((1 - l i) - E) * l i) = 0 := by
      have e : ∀ i, ((1 - l i) - E) ^ 2 + ((1 - l i) - E) * l i = p * p * (1:ℝ) - p * l i := fun i => by rw [hE]; ring
      simp_rw [e]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hR]; ring
    rw [sum_add_distrib] at this; linarith
  rw [h2]
  have e : ∀ i, (1 / R + (H i - Hb) + b * ((1 - l i) - E)) * l i + (1 - l i) * H i =
      1 / R * l i + H i - Hb * l i + b * (((1 - l i) - E) * l i) := fun i => by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hp, hH, hE]
  field_simp; ring

/-- `∑ l e + ∑ (e - E)² = R p E` -/
theorem var_sum (l : ι → ℝ) {R p E : ℝ} (hR : ∑ _i : ι, (1:ℝ) = R) (hp : ∑ i, l i = R * p) (hE : E = 1 - p) :
    ∑ i, l i * (1 - l i) + ∑ i, ((1 - l i) - E) ^ 2 = R * p * E := by
  rw [← sum_add_distrib]
  have e : ∀ i, l i * (1 - l i) + ((1 - l i) - E) ^ 2 = (1 - 2 * p) * l i + p ^ 2 * (1:ℝ) := fun i => by rw [hE]; ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp, hR, hE]; ring

/-- **the gain of one step** (Lemma 12, part 3): `∑ (h l e - T + (1 - π) I) + h/20 ∑ (e - E)² ≥ κ/40 h R p E - 20 R ζ`.
Case 1: `p ≤ 1 - θ`, case 2: `p > 1 - θ`, `θ = κ/(32R)`. -/
theorem gain (l T y π : ι → ℝ) {R p E h κ a ζ : ℝ} (hR : ∑ _i : ι, (1:ℝ) = R) (hp : ∑ i, l i = R * p) (hE : E = 1 - p)
    (R3 : 3 ≤ R) (h0 : 0 ≤ h) (h1 : h ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 2) (a0 : 0 ≤ a) (ha : 3200 * R * a ≤ κ) (ζ0 : 0 ≤ ζ) (ζ1 : ζ ≤ a)
    (l0 : ∀ i, 0 ≤ l i) (l1 : ∀ i, l i ≤ 1 + ζ)
    (T1 : ∀ i, T i ≤ a * h * l i + ζ) (T3 : ∀ i, T i ≤ (2 + a) * (h * y i) + a * h * |1 - l i| + ζ)
    (y0 : ∀ i, -ζ ≤ y i) (y1 : ∀ i, y i ≤ (1 / 2 + a) * (1 - l i) + ζ)
    (π1 : ∀ i, π i ≤ 1 / 2) (π0 : ∀ i, 0 ≤ π i) :
    κ / 40 * h * R * p * E - 20 * R * ζ ≤
      ∑ i, (h * (l i * (1 - l i)) - a * h * (l i * |1 - l i|) - T i + (1 - π i) * ((1 - a) * (κ * h * p) * y i))
        + 1 / 20 * h * ∑ i, ((1 - l i) - E) ^ 2 := by
  have hv := var_sum l hR hp hE
  have R0 : 0 < R := by linarith
  have aκ : a ≤ κ / 9600 := by
    have : 3200 * 3 * a ≤ 3200 * R * a := by gcongr
    linarith
  have a1 : a ≤ 1 / 9600 := by linarith
  have p0 : 0 ≤ p := by
    have : 0 ≤ ∑ i, l i := sum_nonneg fun i _ => l0 i
    rw [hp] at this; exact nonneg_of_mul_nonneg_right this R0
  have cst : ∀ c : ℝ, ∑ _i : ι, c = R * c := fun c => by
    have : ∑ _i : ι, c = ∑ _i : ι, (1:ℝ) * c := by simp
    rw [this, ← sum_mul, hR]
  have p1 : p ≤ 1 + ζ := by
    have : ∑ i, l i ≤ ∑ _i : ι, (1 + ζ) := sum_le_sum fun i _ => l1 i
    rw [hp, cst] at this; exact le_of_mul_le_mul_left this R0
  have V0 : 0 ≤ ∑ i, ((1 - l i) - E) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hζ : h * ζ ≤ ζ := mul_le_of_le_one_left ζ0 h1
  have ab : ∀ i, |1 - l i| ≤ (1 - l i) + 2 * ζ := fun i => abs_le.mpr ⟨by linarith [l1 i], by linarith⟩
  -- the lift by `D` costs nothing
  have I0 : ∀ i, -ζ ≤ (1 - π i) * ((1 - a) * (κ * h * p) * y i) := fun i => by
    have c0 : 0 ≤ (1 - π i) * ((1 - a) * (κ * h * p)) := mul_nonneg (by linarith [π1 i])
      (mul_nonneg (by linarith) (by positivity))
    have c1 : (1 - π i) * ((1 - a) * (κ * h * p)) ≤ 1 := by
      have b1 : κ * h * p ≤ 1 := by
        calc κ * h * p ≤ 1 / 2 * 1 * 2 := by gcongr; linarith
          _ = 1 := by norm_num
      have b2 : (1 - a) * (κ * h * p) ≤ 1 * 1 := mul_le_mul (by linarith) b1 (by positivity) zero_le_one
      have b3 : 0 ≤ (1 - a) * (κ * h * p) := mul_nonneg (by linarith) (by positivity)
      calc _ ≤ 1 * 1 := mul_le_mul (by linarith [π0 i]) (by linarith) b3 zero_le_one
        _ = 1 := one_mul 1
    have := mul_le_mul_of_nonneg_left (y0 i) c0
    have := mul_le_mul_of_nonneg_right c1 ζ0
    nlinarith
  -- `l |e|` against `l e`
  have le1 : ∀ i, a * h * (l i * |1 - l i|) ≤ a * h * l i := fun i => by
    have b : |1 - l i| ≤ 1 := abs_le.mpr ⟨by linarith [l1 i], by linarith [l0 i]⟩
    have := mul_le_mul_of_nonneg_left b (l0 i)
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rcases le_or_gt p (1 - κ / (32 * R)) with hc | hc
  · -- case 1
    have hθ : κ ≤ 32 * R * E := by
      have : κ / (32 * R) ≤ E := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have hle : ∀ i, -(2 * ζ) ≤ l i * (1 - l i) := fun i => by
      rcases le_total (l i) 1 with h | h
      · have := mul_nonneg (l0 i) (by linarith : 0 ≤ 1 - l i); linarith
      · have b1 : l i * (l i - 1) ≤ 2 * ζ := mul_le_mul (by linarith [l1 i]) (by linarith [l1 i]) (by linarith) (by norm_num)
        linarith
    have row : ∀ i, 1 / 20 * h * (l i * (1 - l i)) - 2 * (a * h) * l i - 4 * ζ ≤
        h * (l i * (1 - l i)) - a * h * (l i * |1 - l i|) - T i + (1 - π i) * ((1 - a) * (κ * h * p) * y i) := fun i => by
      have b1 := mul_le_mul_of_nonneg_left (hle i) h0
      have := le1 i; have := T1 i; have := I0 i
      linarith
    have s1 := sum_le_sum fun i (_ : i ∈ univ) => row i
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp, cst] at s1
    have aE : 100 * a ≤ E := by
      have : 3200 * R * a ≤ 32 * R * E := ha.trans hθ
      have : (32 * R) * (100 * a) ≤ (32 * R) * E := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hRp : 0 ≤ h * R * p := by positivity
    have b2 := mul_le_mul_of_nonneg_left aE hRp
    have E0 : 0 ≤ E := by linarith
    have b3 : κ / 40 * (h * R * p * E) ≤ 1 / 80 * (h * R * p * E) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have X0 : 0 ≤ h * R * p * E := mul_nonneg hRp E0
    have b4 : 1 / 20 * h * (∑ i, l i * (1 - l i)) + 1 / 20 * h * ∑ i, ((1 - l i) - E) ^ 2 = 1 / 20 * h * (R * p * E) := by
      rw [← hv]; ring
    have : 0 ≤ R * ζ := by positivity
    linarith
  · -- case 2
    have hκR : κ / (32 * R) ≤ κ / 96 := by gcongr; linarith
    have ph : 1 / 2 ≤ p := by linarith
    -- every drop is close to one
    have ll : ∀ i, 1 - κ / 32 - R * ζ ≤ l i := fun i => by
      classical
      have b1 : ∑ j ∈ univ.erase i, l j ≤ ∑ j ∈ univ.erase i, (1 + ζ) := sum_le_sum fun j _ => l1 j
      have b2 := add_sum_erase univ l (mem_univ i)
      have b3 := add_sum_erase univ (fun _ => 1 + ζ) (mem_univ i)
      rw [cst] at b3
      have b4 : R * (1 - κ / (32 * R)) = R - κ / 32 := by field_simp
      have b5 := mul_lt_mul_of_pos_left hc R0
      rw [b4] at b5
      linarith
    have Ra : R * ζ ≤ κ / 3200 := by
      have : R * ζ ≤ R * a := mul_le_mul_of_nonneg_left ζ1 R0.le
      linarith
    have row : ∀ i, κ / 40 * h * (1 - l i) * (1 + ζ) - 16 * ζ ≤
        h * (l i * (1 - l i)) - a * h * (l i * |1 - l i|) - T i + (1 - π i) * ((1 - a) * (κ * h * p) * y i) := fun i => by
      -- write `e = e⁺ - small`, `y = y⁺ - small`
      set e := 1 - l i with he
      have e0 : 0 ≤ e + ζ := by linarith [l1 i]
      have e1 : e ≤ 1 := by linarith [l0 i]
      have li : l i = 1 - e := by rw [he]; ring
      have Y0 : 0 ≤ y i + ζ := by linarith [y0 i]
      have he0 : 0 ≤ h * (e + ζ) := mul_nonneg h0 e0
      have hY0 : 0 ≤ h * (y i + ζ) := mul_nonneg h0 Y0
      have c1 : κ / 4 - κ / 1000 ≤ (1 - π i) * ((1 - a) * (κ * p)) := by
        have d2 : (1 - a) * (κ * p) ≥ (1 - a) * (κ * (1 - κ / 96)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) κ0.le) (by linarith)
        have d3 : κ / 2 ≤ (1 - a) * (κ * (1 - κ / 96)) := by
          have : 9 / 10 * (9 / 10) ≤ (1 - a) * (1 - κ / 96) :=
              mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
          have := mul_le_mul_of_nonneg_left this κ0.le
          linarith
        have d4 : 1 / 2 * (κ / 2) ≤ (1 - π i) * ((1 - a) * (κ * p)) :=
          mul_le_mul (by linarith [π1 i]) (by linarith) (by positivity) (by linarith [π1 i])
        linarith
      have c2 : (1 - π i) * ((1 - a) * (κ * p)) ≤ 1 := by
        have b1 : κ * p ≤ 1 := by
          calc κ * p ≤ 1 / 2 * 2 := by gcongr; linarith
            _ = 1 := by norm_num
        have b2 : (1 - a) * (κ * p) ≤ 1 * 1 := mul_le_mul (by linarith) b1 (by positivity) zero_le_one
        have b3 : 0 ≤ (1 - a) * (κ * p) := mul_nonneg (by linarith) (by positivity)
        calc _ ≤ 1 * 1 := mul_le_mul (by linarith [π0 i]) (by linarith) b3 zero_le_one
          _ = 1 := one_mul 1
      obtain ⟨g, hg⟩ : ∃ g, g = (1 - π i) * ((1 - a) * (κ * p)) := ⟨_, rfl⟩
      rw [← hg] at c1 c2
      have eI : (1 - π i) * ((1 - a) * (κ * h * p) * y i) = g * (h * y i) := by rw [hg]; ring
      rw [eI]
      -- `T - I`
      have t1 : (2 + a - g) * (h * (y i + ζ)) ≤ (2 + a - κ / 4 + κ / 1000) * (h * ((1 / 2 + a) * (e + ζ) + 2 * ζ)) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left ?_ h0) hY0 (by linarith)
        have := y1 i
        have : 0 ≤ (1 / 2 + a) * ζ := by positivity
        linarith
      have t2 : (2 + a - κ / 4 + κ / 1000) * (1 / 2 + a) ≤ 1 - κ / 8 + κ / 1000 := by
        have := mul_le_mul_of_nonneg_right (show 2 + a - κ / 4 + κ / 1000 ≤ 3 by linarith) a0
        linarith
      have t3 := mul_le_mul_of_nonneg_right t2 he0
      have t4 : (2 + a - κ / 4 + κ / 1000) * (h * (2 * ζ)) ≤ 6 * ζ := by
        have : (2 + a - κ / 4 + κ / 1000) * (h * (2 * ζ)) ≤ 3 * (1 * (2 * ζ)) := by gcongr; linarith
        linarith
      have t5 : (2 + a - g) * (h * ζ) ≥ 0 := mul_nonneg (by linarith) (by positivity)
      have t6 : a * h * |e| ≤ a * (h * (e + ζ)) + ζ := by
        have := mul_le_mul_of_nonneg_left (ab i) (show 0 ≤ a * h by positivity)
        have : a * (h * ζ) ≤ 1 * ζ := mul_le_mul (by linarith) hζ (by positivity) zero_le_one
        linarith
      -- `h l e`
      have t7 : (1 - κ / 32 - κ / 3200) * (h * (e + ζ)) ≤ l i * (h * (e + ζ)) :=
        mul_le_mul_of_nonneg_right (by linarith [ll i]) he0
      have t8 : l i * (h * ζ) ≤ 2 * ζ := mul_le_mul (by linarith [l1 i]) hζ (by positivity) (by norm_num)
      have t9 : a * h * (l i * |e|) ≤ 2 * (a * h * |e|) := by
        have : l i * |e| ≤ 2 * |e| := mul_le_mul_of_nonneg_right (by linarith [l1 i]) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ a * h by positivity)
        linarith
      have ta : a * (h * (e + ζ)) ≤ κ / 9600 * (h * (e + ζ)) := mul_le_mul_of_nonneg_right aκ he0
      have tb : κ / 40 * h * e * (1 + ζ) ≤ κ / 20 * (h * (e + ζ)) := by
        have : κ / 40 * h * e * (1 + ζ) ≤ κ / 40 * h * (e + ζ) * (1 + ζ) := by gcongr; linarith
        have : κ / 40 * h * (e + ζ) * (1 + ζ) ≤ κ / 40 * h * (e + ζ) * 2 := by gcongr; linarith
        linarith
      have := T3 i
      have tc : 0 ≤ κ * (h * (e + ζ)) := by positivity
      linarith
    have s1 := sum_le_sum fun i (_ : i ∈ univ) => row i
    have e2 : ∑ i, (1 - l i) = R * E := by rw [sum_sub_distrib, hR, hp, hE]; ring
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, e2, cst] at s1
    have b5 : κ / 40 * h * R * p * E ≤ κ / 40 * (h * (R * E)) * (1 + ζ) + R * ζ := by
      rcases le_total 0 E with hE0 | hE0
      · have : κ / 40 * (h * (R * E)) * p ≤ κ / 40 * (h * (R * E)) * (1 + ζ) := by gcongr
        have : 0 ≤ R * ζ := by positivity
        linarith
      · have b6 : -(κ / 40 * (h * (R * E)) * (1 + ζ - p)) ≤ R * ζ := by
          have c1 : -E ≤ ζ := by linarith
          have c2 : κ / 40 * h * (1 + ζ - p) ≤ 1 := by
            calc _ ≤ 1 * 1 * (1:ℝ) := by gcongr <;> linarith
              _ = 1 := by norm_num
          have c3 : 0 ≤ κ / 40 * h * (1 + ζ - p) := mul_nonneg (by positivity) (by linarith)
          have := mul_le_mul c2 (mul_le_mul_of_nonneg_left c1 R0.le) (mul_nonneg R0.le (by linarith)) zero_le_one
          linarith
        linarith
    have := mul_nonneg h0 V0
    have : 0 ≤ R * ζ := by positivity
    linarith

end Corner
