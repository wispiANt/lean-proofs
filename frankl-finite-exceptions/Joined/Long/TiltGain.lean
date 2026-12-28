module

public import Joined.Tree.MarkedGain

@[expose] public section

/-! §33.4. Finite gains of the two tilts of §28.1.

For a weight which is a decreasing function of the signed coefficient every
term of the symmetric difference sum has the same sign, so the relative form
of (25.2) applies without an additive error. -/

open Finset LastTools WindowTree

namespace WindowLong

variable {α : Type*} [DecidableEq α]

theorem monotone_tilt_gain (M : Finset α) (w y : α → ℝ) (k : ℕ) (L : ℝ)
    (hcenter : ∑ x ∈ M, y x = 0)
    (hanti : ∀ x ∈ M, ∀ z ∈ M, 0 ≤ (y x - y z) * (w z - w x))
    (hL : ∀ x ∈ M, ∀ z ∈ M, x ≠ z → L ≤ inclusionCoefficient M w k x z) :
    L * ∑ x ∈ M, -y x * w x ≤ ∑ x ∈ M, -y x * wincl M w (k + 1) {x} := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcard : (0 : ℝ) < M.card := by exact_mod_cast hne.card_pos
  have hsym (p : α → ℝ) : ∑ x ∈ M, ∑ z ∈ M, (y x - y z) * (p z - p x) =
      2 * M.card * ∑ x ∈ M, -y x * p x := by
    have h1 : ∀ x ∈ M, ∑ z ∈ M, (y x - y z) * (p z - p x) =
        y x * (∑ z ∈ M, p z) + M.card * (-y x * p x) + ∑ z ∈ M, -y z * p z := by
      intro x _
      have : ∑ z ∈ M, (y x - y z) * (p z - p x) =
          ∑ z ∈ M, (y x * p z + -y x * p x + (-y z * p z) + p x * y z) :=
        sum_congr rfl fun z _ => by ring
      rw [this]
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, hcenter]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← sum_mul, hcenter, ← mul_sum,
      sum_const, nsmul_eq_mul]
    ring
  have h : L * ∑ x ∈ M, ∑ z ∈ M, (y x - y z) * (w z - w x) ≤
      ∑ x ∈ M, ∑ z ∈ M, (y x - y z) * (wincl M w (k+1) {z} - wincl M w (k+1) {x}) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    by_cases hxz : x = z
    · subst hxz; simp
    · have e : wincl M w (k+1) {z} - wincl M w (k+1) {x} =
          (w z - w x) * inclusionCoefficient M w k x z := by
        have := inclusion_difference M w k hx hz hxz
        linarith
      rw [e]
      calc _ = (y x - y z) * (w z - w x) * L := by ring
        _ ≤ (y x - y z) * (w z - w x) * inclusionCoefficient M w k x z :=
          mul_le_mul_of_nonneg_left (hL x hx z hz hxz) (hanti x hx z hz)
        _ = _ := by ring
  rw [hsym w, hsym fun x => wincl M w (k+1) {x}] at h
  have h2 : (2 * (M.card : ℝ)) * (L * ∑ x ∈ M, -y x * w x) ≤
      (2 * (M.card : ℝ)) * ∑ x ∈ M, -y x * wincl M w (k+1) {x} := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The full tilt of §28.1 without the inactive truncation. -/
noncomputable def fullTilt (ε y : ℝ) : ℝ := min (1 - ε) (2 * y)

theorem fullTilt_mono (ε : ℝ) : Monotone (fullTilt ε) := fun x y h =>
  min_le_min le_rfl (by linarith)

/-- Pointwise comparison of the linear gain with the squared rounding error. -/
theorem rounding_pointwise {y ε : ℝ} (hy : y ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) :
    (y - if 1/2 < y then 1 else 0)^2 ≤ y * fullTilt ε y - y^2 + 4 * ε * y^2 := by
  unfold fullTilt
  rcases le_total (1 - ε) (2 * y) with h | h
  · rw [min_eq_left h]
    split
    · rename_i h'
      nlinarith only [h', hy, hε, mul_nonneg hε (by linarith : (0:ℝ) ≤ 4*y - 1)]
    · rename_i h'
      nlinarith only [h', h, hε, hε', mul_nonneg hε (by linarith : (0:ℝ) ≤ 4*y - 1)]
  · rw [min_eq_right h]
    split
    · linarith
    · nlinarith only [mul_nonneg hε (sq_nonneg y)]

/-- One part of the full design. The parameters measure the four relative errors. -/
theorem full_part_gain (M : Finset α) (y : α → ℝ) (k : ℕ) {C ε A mult rows θ : ℝ}
    (hcenter : ∑ x ∈ M, y x = 0) (hC : ∀ x ∈ M, |y x| ≤ C)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hrows : 0 < rows) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/6)
    (hk : k + 1 ≤ M.card) (hmult : 1 - θ ≤ mult)
    (hsize : (1 - θ) * A * M.card ≤ (k : ℝ) + 1)
    (hsmall : ((k : ℝ) + 1) * (1 + 2 * C) ≤ θ / 3 * (ε * M.card))
    (hsum : ∑ x ∈ M, |y x| ≤ θ * M.card) :
    (1 - 6 * θ) * A / rows * ∑ x ∈ M, y x * fullTilt ε (y x) ≤
      markedGain M (fun x => 1 - fullTilt ε (y x)) y (k + 1) mult rows := by
  set w : α → ℝ := fun x => 1 - fullTilt ε (y x) with hw
  have hcard : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  have hwlow (x : α) : ε ≤ w x := by
    have : fullTilt ε (y x) ≤ 1 - ε := min_le_left _ _
    simp only [hw]; linarith
  have hC0 : 0 ≤ C := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < M.card by omega)
    exact (abs_nonneg _).trans (hC x hx)
  have hwup (x : α) (hx : x ∈ M) : w x ≤ 1 + 2 * |y x| := by
    have h1 := neg_abs_le (y x)
    have : -(2 * |y x|) ≤ fullTilt ε (y x) := le_min (by linarith [abs_nonneg (y x)]) (by linarith)
    simp only [hw]; linarith
  have hB (x : α) (hx : x ∈ M) : w x ≤ 1 + 2 * C := (hwup x hx).trans (by linarith [hC x hx])
  set S := ∑ z ∈ M, w z with hS
  have hSlow : ε * M.card ≤ S := by
    have := sum_le_sum fun x (_ : x ∈ M) => hwlow x
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hSpos : 0 < S := (by positivity : 0 < ε * (M.card : ℝ)).trans_le hSlow
  have hSup : S ≤ (1 + 2 * θ) * M.card := by
    have := sum_le_sum hwup
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at this
    linarith
  set e := ((k : ℝ) + 1) * (1 + 2 * C) / S with he
  have heθ : e ≤ θ / 3 := by
    rw [he, div_le_iff₀ hSpos]
    exact hsmall.trans (mul_le_mul_of_nonneg_left hSlow (by positivity))
  have hgain := monotone_tilt_gain M w y k ((1 - 3 * e) * ((k : ℝ) + 1) / S) hcenter
    (fun x _ z _ => by
      simp only [hw]
      rcases le_total (y x) (y z) with h | h
      · have := fullTilt_mono ε h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have := fullTilt_mono ε h
        exact mul_nonneg (by linarith) (by linarith))
    (fun x hx z hz hxz => (inclusionCoefficient_bounds M w k (1 + 2 * C)
      (fun x _ => hε.trans_le (hwlow x)) hB hk hx hz hxz (by
        change e ≤ 1/4; linarith)).1)
  have hyw : ∑ x ∈ M, -y x * w x = ∑ x ∈ M, y x * fullTilt ε (y x) := by
    have : ∑ x ∈ M, -y x * w x = ∑ x ∈ M, (y x * fullTilt ε (y x) - y x) :=
      sum_congr rfl fun x _ => by simp only [hw]; ring
    rw [this, sum_sub_distrib, hcenter, sub_zero]
  rw [hyw] at hgain
  set G := ∑ x ∈ M, y x * fullTilt ε (y x)
  have hG : 0 ≤ G := sum_nonneg fun x _ => by
    rcases le_total 0 (y x) with h | h
    · exact mul_nonneg h (le_min (by linarith) (by linarith))
    · exact mul_nonneg_of_nonpos_of_nonpos h ((min_le_right _ _).trans (by linarith))
  have hcoef : (1 - 5 * θ) * A ≤ (1 - 3 * e) * ((k : ℝ) + 1) / S := by
    rw [le_div_iff₀ hSpos]
    calc (1 - 5 * θ) * A * S ≤ (1 - 5 * θ) * A * ((1 + 2 * θ) * M.card) :=
          mul_le_mul_of_nonneg_left hSup (mul_nonneg (by linarith) hA)
      _ = ((1 - 5 * θ) * (1 + 2 * θ)) * (A * M.card) := by ring
      _ ≤ ((1 - θ) * (1 - θ)) * (A * M.card) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [hθ]
      _ = (1 - θ) * ((1 - θ) * A * M.card) := by ring
      _ ≤ (1 - θ) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hsize (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 := (mul_le_mul_of_nonneg_right hcoef hG).trans hgain
  unfold markedGain
  have h0 : 0 ≤ (1 - 5 * θ) * A * G := mul_nonneg (mul_nonneg (by linarith) hA) hG
  calc _ ≤ (1 - θ) / rows * ((1 - 5 * θ) * A * G) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hrows.le
        have : (1 - 6 * θ) ≤ (1 - θ) * (1 - 5 * θ) := by nlinarith only [sq_nonneg θ]
        have hAG : 0 ≤ A * G := mul_nonneg hA hG
        nlinarith only [mul_le_mul_of_nonneg_right this hAG]
    _ ≤ mult / rows * ((1 - 5 * θ) * A * G) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) hrows.le)

/-- The adverse coefficients of the marked tilt. -/
noncomputable def adverse (y : ℝ) : ℝ := if y ≤ -(1/2) then -y else 0

theorem adverse_nonneg (y : ℝ) : 0 ≤ adverse y := by
  unfold adverse; split <;> linarith

theorem adverse_le (y : ℝ) : adverse y ≤ |y| := by
  unfold adverse; split
  · exact neg_le_abs y
  · exact abs_nonneg y

theorem adverse_le_sq (y : ℝ) : adverse y ≤ 2 * adverse y^2 := by
  unfold adverse; split
  · nlinarith
  · simp

theorem adverse_mul_abs (y : ℝ) : adverse y * |y| = adverse y^2 := by
  unfold adverse; split
  · rw [abs_of_nonpos (by linarith)]; ring
  · simp

/-- One part of the marked design of §28.1. -/
theorem marked_part_gain (M : Finset α) (y : α → ℝ) (k : ℕ) {C ε₀ g mult rows V : ℝ}
    (hne : M.Nonempty) (hcenter : ∑ x ∈ M, y x = 0) (hC : ∀ x ∈ M, |y x| ≤ C)
    (hrows : 0 < rows) (hV : 0 < V) (hg : 0 < g) (hε₀ : 0 < ε₀)
    (hg₁ : rows * g ≤ 2 * M.card) (hg₂ : (M.card : ℝ) ≤ 2 * (rows * g))
    (hk : k + 1 ≤ M.card) (hmult : 1/2 ≤ mult) (hk' : ε₀ * rows / 2 ≤ (k : ℝ) + 1)
    (hsmall : ((k : ℝ) + 1) * (1 + 1 / V * g * C) ≤ M.card / 12)
    (hsum : ∑ x ∈ M, (y x)^2 ≤ rows * V) :
    ε₀ * (∑ x ∈ M, (adverse (y x))^2) ≤ 60 * (rows * V) *
      markedGain M (fun x => 1 + 1 / V * g * adverse (y x)) y (k + 1) mult rows := by
  set a : α → ℝ := fun x => adverse (y x) with ha
  have hcard : (0 : ℝ) < M.card := by exact_mod_cast hne.card_pos
  have hsupp : ∀ x ∈ M, a x ≠ 0 → y x < 0 := by
    intro x _ h
    by_contra h'
    exact h (by simp only [ha, adverse]; rw [ite_eq_right (by linarith)])
  have hVg : 0 ≤ 1 / V * g := by positivity
  set S := ∑ x ∈ M, (1 + 1 / V * g * a x) with hS
  have hSlow : (M.card : ℝ) ≤ S := by
    have : ∑ x ∈ M, (1 : ℝ) ≤ S := sum_le_sum fun x _ =>
      le_add_of_nonneg_right (mul_nonneg hVg (adverse_nonneg _))
    simpa using this
  have hSpos : 0 < S := hcard.trans_le hSlow
  set A := ∑ x ∈ M, (a x)^2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hAle : A ≤ rows * V := (sum_le_sum fun x _ => by
    rw [← sq_abs (y x)]
    exact pow_le_pow_left₀ (adverse_nonneg _) (adverse_le _) 2).trans hsum
  have hSup : S ≤ 5 * M.card := by
    have h1 : ∑ x ∈ M, a x ≤ 2 * A := by
      rw [hA, mul_sum]; exact sum_le_sum fun x _ => adverse_le_sq _
    have h2 : S = M.card + 1 / V * g * ∑ x ∈ M, a x := by
      rw [hS, sum_add_distrib, ← mul_sum]; simp
    rw [h2]
    have h3 : 1 / V * g * ∑ x ∈ M, a x ≤ 1 / V * g * (2 * (rows * V)) :=
      mul_le_mul_of_nonneg_left (by linarith) hVg
    have h4 : 1 / V * g * (2 * (rows * V)) = 2 * (rows * g) := by field_simp
    linarith
  have hrel := markedGain_relative M y a k hne hcenter (fun x _ => adverse_nonneg _) hsupp
    (1 / V) g mult rows (1 + 1 / V * g * C) (by positivity) hg.le (by linarith) hrows.le hk
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left ((adverse_le (y x)).trans (hC x hx)) hVg
      linarith)
    (by
      change _ / S ≤ _
      rw [div_le_iff₀ hSpos]; linarith)
  have he : ((k : ℝ) + 1) * (1 + 1 / V * g * C) / S ≤ 1/12 := by
    rw [div_le_iff₀ hSpos]; linarith
  have h := hrel.1
  have hsq : ∑ x ∈ M, a x * |y x| = A := sum_congr rfl fun x _ => adverse_mul_abs _
  rw [hsq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 60 * (rows * V)))
  have hX : ε₀ / (40 * rows * V) * A ≤
      ((k : ℝ) + 1) / S * (mult / rows * (1 / V * g) * A) := by
    have h1 : ε₀ * rows / 2 / (5 * M.card) ≤ ((k : ℝ) + 1) / S := by gcongr
    have h2 : (1/2) / rows * (1 / V * (M.card / (2 * rows))) ≤ mult / rows * (1 / V * g) := by
      gcongr
      rw [div_le_iff₀ (by positivity)]; linarith
    calc _ = ε₀ * rows / 2 / (5 * M.card) *
          ((1/2) / rows * (1 / V * (M.card / (2 * rows))) * A) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hY : 0 ≤ ((k : ℝ) + 1) / S * (mult / rows * (1 / V * g) * A) :=
    le_trans (by positivity) hX
  calc ε₀ * A = 60 * (rows * V) * (1/60 * (ε₀ / (rows * V) * A)) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have e : ε₀ / (40 * rows * V) * A = 1/40 * (ε₀ / (rows * V) * A) := by field_simp
      rw [e] at hX
      have h34 : (3/4 : ℝ) ≤ 1 - 3 * (((k : ℝ) + 1) * (1 + 1 / V * g * C) / S) := by linarith
      have := mul_le_mul_of_nonneg_right h34 hY
      linarith

end WindowLong
