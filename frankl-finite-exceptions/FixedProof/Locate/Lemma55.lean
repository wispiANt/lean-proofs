module

public import FixedProof.Locate.Weights

@[expose] public section

/-!
# Lemma 55 (best tilt), finite form

With `a = dir f`, the weights of `Weights.lean` for `λ = lamT n h (g-h)` and Lemma 54:
`E f ≤ 1/2 − κ₁ n² λ/(r d (n−d)) + C (errors of Lemma 54 + λ (τ + (g−h)/n + S_a^{3/4}))`, `S_a = τ + θ + B`.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- the final arithmetic of Lemma 55 -/
lemma l55_arith {EF R k kap X Y I D τ l p₀ e lerr : ℝ} (hT : EF + k * I ≤ 1 / 2 + e) (hI : X - Y ≤ I) (k0 : 0 ≤ k) (k1 : k ≤ 1) (Y0 : 0 ≤ Y)
    (X0 : 0 ≤ X) (hk : kap - D - 6 * τ ≤ k) (hX : X ≤ l / p₀ ^ 2) (hD : D + 6 * τ ≤ R) (R0 : 0 ≤ R) (hY : Y ≤ lerr) (l0 : 0 ≤ l) (hp : 0 < p₀) :
    EF ≤ 1 / 2 - kap * X + e + R * l / p₀ ^ 2 + lerr := by
  have h1 : k * (X - Y) ≤ k * I := mul_le_mul_of_nonneg_left hI k0
  have h2 : k * Y ≤ Y := by nlinarith
  have h3 : (kap - D - 6 * τ) * X ≤ k * X := mul_le_mul_of_nonneg_right hk X0
  have h4 : (D + 6 * τ) * X ≤ R * (l / p₀ ^ 2) := by
    by_cases hD0 : 0 ≤ D + 6 * τ
    · exact mul_le_mul hD hX X0 R0
    · nlinarith [mul_nonneg R0 (div_nonneg l0 (sq_nonneg p₀))]
  have : R * (l / p₀ ^ 2) = R * l / p₀ ^ 2 := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 55 for any slope `l` whose positive part fits, retaining the truncated defect (`∑ (−u/n − l a)₊ ≤ h`). `h` holes and `g` repeats: `h = s₁ − 1`, `g = u + s₁ − 1`. -/
theorem best_tilt_gen {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ C ε c₀ : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 < c₀ ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ)
      {γ η B τ b β Λ l : ℝ}, Last.Shifted F → Last.Feasible r s F → h < s → 0 < h → h ≤ g → 2 ≤ g →
      Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε → E d (fun X => |Last.ind F X - half c X|) ≤ ε → ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η →
      Dir (dir d (Last.ind F)) τ → τ ≤ ε → 0 ≤ l → ∑ y, mpart n ((g : ℝ) - h) l (dir d (Last.ind F)) y ≤ h → E d (fun X => |Last.ind F X - half (dir d (Last.ind F)) X|) ≤ ε →
      0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      0 < b → γ ≤ b → 4 * l ^ 2 ≤ b ^ 2 → 2 * (l * τ) + (g : ℝ) / n ≤ b ^ 2 → (h : ℝ) * g / n ≤ b ^ 2 →
      0 < β → β ≤ 1 → 1 ≤ β * n → r * (β * n + 1) ≤ (n : ℝ) - h - g - r → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * b ^ 2 ≤ β → 384 * b ^ 2 ≤ p₀ →
      E d (Last.ind F) + c₀ * E d (famD F c) ≤ 1 / 2 - kap n d * ((n : ℝ) ^ 2 * l / (r * d * (n - d))) +
        C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2 +
          l * (τ + ((g : ℝ) - h) / n + √(pw (τ + θ + B)))) := by
  haveI : NeZero r := ⟨by omega⟩
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ₁, c0, C, ε, k0, c00, C1, ε0, T54⟩ := tilted_design hr hp
  obtain ⟨κM, kM0, kM1, CM, εM, CM1, εM0, εM1, HM⟩ := mean_bound hr hp
  have CM0 : (0 : ℝ) ≤ CM := by linarith
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = √(pw CM) + 6 := ⟨_, rfl⟩
  have R00 : 0 ≤ R0 := by rw [hR0]; positivity
  have Cq0 : 0 ≤ (R0 + 3) / p₀ ^ 2 := by positivity
  have Cq : 1 ≤ C + (R0 + 3) / p₀ ^ 2 := by linarith
  refine ⟨C + (R0 + 3) / p₀ ^ 2, min (min ε εM) 1, c0 / 2, Cq, lt_min (lt_min ε0 εM0) one_pos, by positivity,
    fun {n d h g s q θ} N F c γ η B τ b β Λ l hs hf hhs h0 hhg g2 hc γ0 hγ hq hE hη ha hτ l0 hT hEa B0 hB b0 γb V M HG β0 β1 βn βk Λ0 hβ hpb => ?_⟩
  have hε : min (min ε εM) 1 ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hεM : min (min ε εM) 1 ≤ εM := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : min (min ε εM) 1 ≤ 1 := min_le_right _ _
  obtain ⟨d0, dn⟩ := N.d0 hp
  have n0 := N.n0
  have hn : 0 < n := by exact_mod_cast n0
  -- the layout
  obtain ⟨L⟩ := exists_layout (R := r) (n := n) (d := d) (h := h) (g := g) (by omega) N.hn N.room
  have Lk : β * n + 1 ≤ L.k := by
    have := L.few
    have : (n : ℝ) < r * L.k + h + g + r := by exact_mod_cast this
    nlinarith
  -- the weights
  have p12 : p₀ ≤ 1 / 2 := by linarith [N.lo, N.hi]
  have hhg' : (h : ℝ) ≤ g := by exact_mod_cast hhg
  have W := wt_weights (A := 1) (z := b) hn h0 hhg g2 ha.sum ha.norm ha.le l0 hT le_rfl b0.le (by linarith) (by linarith) (by linarith)
  have Bs : Wt.Sm 1 b b γ := ⟨b0, by ring, γb, by linarith⟩
  have T := T54 N L F c hs hf hhs hc γ0 (hγ.trans hε) (hq.trans hε) (hE.trans hε) hη B0 hB W Bs β0 β1 βn Lk Λ0 (by linarith) (by linarith)
  -- the linear term
  set a := dir d (Last.ind F) with ha'
  set k := knorm d (Last.ind F) with hk
  have lin : ∑ x, vbar r n d h g (fH n h g l a) (fR n h g l a) x * cen d (Last.ind F) x = k * ∑ x, a x * vbar r n d h g (fH n h g l a) (fR n h g l a) x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [← knorm_mul_dir (d := d) (Last.ind F) x]; ring
  rw [lin] at T
  have I := inner_vbar (by omega : 0 < r) hn h0 hhg d0 dn N.hn ha.sum ha.norm l0
  -- k and the defect at a
  have ind01 : ∀ X, 0 ≤ Last.ind F X ∧ Last.ind F X ≤ 1 := fun X => ⟨Last.ind_nonneg F X, Last.ind_le_one F X⟩
  have KE := knorm_eq d0 dn ind01 ha (hτ.trans hε1)
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (ha.le ⟨0, hn⟩)
  obtain ⟨-, -, hM3, -⟩ := HM N F a τ 0 B hs hf hhs ha τ0 (hτ.trans hεM) (hq.trans hεM) (hEa.trans hεM) (le_of_eq (by simp [ha'])) B0 hB
  have Sa0 : 0 ≤ τ + θ + 0 + B := by linarith [N.θ0]
  have hD : defect d (Last.ind F) a ≤ √(pw CM) * √(pw (τ + θ + B)) := by
    rw [← Real.sqrt_mul (pw_nonneg CM0), ← pw_mul CM0]
    refine Real.le_sqrt_of_sq_le ?_
    have : CM * (τ + θ + 0 + B) * √(CM * (τ + θ + 0 + B)) = pw (CM * (τ + θ + B)) := by unfold pw; ring_nf
    linarith
  have k0' : 0 ≤ k := knorm_nonneg _
  have k1' : k ≤ 1 := knorm_le_one d0 dn ind01
  -- the sizes
  have dn' : (d : ℝ) < n := by exact_mod_cast dn
  have nd0 : (0 : ℝ) < n - d := by linarith
  have dp : (0 : ℝ) < d := by exact_mod_cast d0
  have hX : (n : ℝ) ^ 2 * l / (r * d * (n - d)) ≤ l / p₀ ^ 2 := by
    have lo := N.lo; have hi := N.hi
    have a1 : p₀ * n ≤ d := by rw [le_div_iff₀ n0] at lo; linarith
    have a2 : p₀ * n ≤ n - d := by rw [div_le_iff₀ n0] at hi; linarith
    have a3 : p₀ ^ 2 * n ^ 2 ≤ r * d * (n - d) := by
      have h1 : (p₀ * n) * (p₀ * n) ≤ d * (n - d) := mul_le_mul a1 a2 (by positivity) dp.le
      have h2 : (d : ℝ) * (n - d) ≤ r * d * (n - d) := by
        have : (d : ℝ) * (n - d) * 1 ≤ d * (n - d) * r := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e1 : (d : ℝ) * (n - d) * r = r * d * (n - d) := by ring
        linarith
      have e2 : p₀ ^ 2 * n ^ 2 = (p₀ * n) * (p₀ * n) := by ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left a3 l0
    have e : (n : ℝ) ^ 2 * l * p₀ ^ 2 = l * (p₀ ^ 2 * n ^ 2) := by ring
    have e' : l * (r * d * (n - d)) = l * ((r : ℝ) * d * (n - d)) := rfl
    linarith
  have X0 : 0 ≤ (n : ℝ) ^ 2 * l / (r * d * (n - d)) := by positivity
  have hgh : (0 : ℝ) ≤ (g : ℝ) - h := by linarith
  have Y0 : 0 ≤ 3 * n * ((g : ℝ) - h) * l / (r * d * (n - d)) := by positivity
  have hY : 3 * n * ((g : ℝ) - h) * l / (r * d * (n - d)) ≤ 3 / p₀ ^ 2 * (l * (((g : ℝ) - h) / n)) := by
    have : 3 * n * ((g : ℝ) - h) * l / (r * d * (n - d)) = 3 * (((g : ℝ) - h) / n) * ((n : ℝ) ^ 2 * l / (r * d * (n - d))) := by
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 3 * (((g : ℝ) - h) / n))
    have e : 3 * (((g : ℝ) - h) / n) * (l / p₀ ^ 2) = 3 / p₀ ^ 2 * (l * (((g : ℝ) - h) / n)) := by ring
    linarith
  have hFB : 0 ≤ (c0 / 2) * E d (famB F c κ₁) :=
    mul_nonneg (by positivity) (E_nonneg fun X _ => (evB_mem _ _ _).1)
  have hRD : defect d (Last.ind F) a + 6 * τ ≤ √(pw CM) * √(pw (τ + θ + B)) + 6 * τ := by linarith
  have fin := l55_arith (EF := E d (Last.ind F) + c0 / 2 * E d (famD F c)) (k := k) (kap := kap n d) (I := ∑ x, a x * vbar r n d h g (fH n h g l a) (fR n h g l a) x)
    (e := C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2))
    (by linarith) I k0' k1' Y0 X0 (by linarith [(abs_le.1 KE).1]) hX hRD (by positivity) hY l0 hp
  -- collect
  set Er := γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2 with hEr
  have Er0 : 0 ≤ Er := by
    rw [hEr]; have := pw_nonneg b0.le; have := Real.exp_nonneg (-Λ / 2)
    have η0 : 0 ≤ η := hη.trans' (sum_nonneg fun x _ => sq_nonneg _)
    have := N.θ0
    have := pw_nonneg (by linarith : 0 ≤ γ + θ + η + B)
    have := sq_nonneg (γ + θ + η + B); have := sq_nonneg b
    linarith
  set G := τ + ((g : ℝ) - h) / n + √(pw (τ + θ + B)) with hG
  have sq0 := Real.sqrt_nonneg (pw (τ + θ + B))
  have gn0 : 0 ≤ ((g : ℝ) - h) / n := by positivity
  have pC := Real.sqrt_nonneg (pw CM)
  have e2 : (√(pw CM) * √(pw (τ + θ + B)) + 6 * τ) * l / p₀ ^ 2 + 3 / p₀ ^ 2 * (l * (((g : ℝ) - h) / n)) ≤ (R0 + 3) / p₀ ^ 2 * (l * G) := by
    rw [hR0, hG]
    have : (√(pw CM) * √(pw (τ + θ + B)) + 6 * τ) * l / p₀ ^ 2 + 3 / p₀ ^ 2 * (l * (((g : ℝ) - h) / n)) =
        (√(pw CM) * (l * √(pw (τ + θ + B))) + 6 * (l * τ) + 3 * (l * (((g : ℝ) - h) / n))) / p₀ ^ 2 := by ring
    rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    have e3 : (√(pw CM) + 6 + 3) * (l * (τ + ((g : ℝ) - h) / n + √(pw (τ + θ + B)))) =
        √(pw CM) * (l * √(pw (τ + θ + B))) + 6 * (l * τ) + 3 * (l * (((g : ℝ) - h) / n)) +
        (√(pw CM) * (l * τ) + √(pw CM) * (l * (((g : ℝ) - h) / n)) + 6 * (l * (((g : ℝ) - h) / n)) + 6 * (l * √(pw (τ + θ + B))) + 3 * (l * τ) + 3 * (l * √(pw (τ + θ + B)))) := by ring
    have m1 := mul_nonneg l0 sq0; have m2 := mul_nonneg l0 τ0; have m3 := mul_nonneg l0 gn0
    have := mul_nonneg pC m2; have := mul_nonneg pC m3
    linarith
  have : C * (Er + l * G) + (R0 + 3) / p₀ ^ 2 * (l * G) ≤ (C + (R0 + 3) / p₀ ^ 2) * (Er + l * G) := by
    have : 0 ≤ (R0 + 3) / p₀ ^ 2 * Er := by positivity
    have e4 : (C + (R0 + 3) / p₀ ^ 2) * (Er + l * G) = C * (Er + l * G) + (R0 + 3) / p₀ ^ 2 * (l * G) + (R0 + 3) / p₀ ^ 2 * Er := by ring
    linarith
  have e5 : C * Er + (√(pw CM) * √(pw (τ + θ + B)) + 6 * τ) * l / p₀ ^ 2 + 3 / p₀ ^ 2 * (l * (((g : ℝ) - h) / n)) ≤
      C * (Er + l * G) + (R0 + 3) / p₀ ^ 2 * (l * G) := by
    have lG : 0 ≤ l * G := mul_nonneg l0 (by positivity)
    have : C * Er ≤ C * (Er + l * G) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

/-- **Lemma 55** (best tilt), first part, finite form. `h = s₁ − 1` holes, `g = u + s₁ − 1` repeats. -/
theorem best_tilt {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ)
      {γ η B τ b β Λ : ℝ}, Last.Shifted F → Last.Feasible r s F → h < s → 0 < h → h ≤ g → 2 ≤ g →
      Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε → E d (fun X => |Last.ind F X - half c X|) ≤ ε → ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η →
      Dir (dir d (Last.ind F)) τ → τ ≤ ε → E d (fun X => |Last.ind F X - half (dir d (Last.ind F)) X|) ≤ ε →
      0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      0 < b → γ ≤ b → 4 * lamT n h ((g : ℝ) - h) ^ 2 ≤ b ^ 2 → 2 * (lamT n h ((g : ℝ) - h) * τ) + (g : ℝ) / n ≤ b ^ 2 → (h : ℝ) * g / n ≤ b ^ 2 →
      0 < β → β ≤ 1 → 1 ≤ β * n → r * (β * n + 1) ≤ (n : ℝ) - h - g - r → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * b ^ 2 ≤ β → 384 * b ^ 2 ≤ p₀ →
      E d (Last.ind F) ≤ 1 / 2 - kap n d * ((n : ℝ) ^ 2 * lamT n h ((g : ℝ) - h) / (r * d * (n - d))) +
        C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2 +
          lamT n h ((g : ℝ) - h) * (τ + ((g : ℝ) - h) / n + √(pw (τ + θ + B)))) := by
  obtain ⟨C, ε, c₀, C1, ε0, hc₀, H⟩ := best_tilt_gen hr hp
  refine ⟨C, ε, C1, ε0, fun {n d h g s q θ} N F c γ η B τ b β Λ hs hf hhs h0 hhg g2 hc γ0 hγ hq hE hη ha hτ hEa B0 hB b0 γb V M HG
    β0 β1 βn βk Λ0 hβ hpb => ?_⟩
  have hn : 0 < n := by exact_mod_cast N.n0
  have hhg' : (h : ℝ) ≤ g := by exact_mod_cast hhg
  have bound := H N F c hs hf hhs h0 hhg g2 hc γ0 hγ hq hE hη ha hτ (by unfold lamT; positivity)
    (tilt_sum_le (T := (h : ℝ)) (u := (g : ℝ) - h) hn ha.sum ha.norm (Nat.cast_nonneg _) (by linarith)) hEa B0 hB b0 γb V M HG
    β0 β1 βn βk Λ0 hβ hpb
  have hd : 0 ≤ E d (famD F c) := E_nonneg fun X _ => by unfold famD; positivity
  linarith [mul_nonneg hc₀.le hd]

/-- **Lemma 55**, second part: if `a` is far from every `−V_j/‖V_j‖` with `j` near the width `n t/(2t+u)`, the slope gains the factor `1 + ε₀²/100`. `h = s₁ − 1` holes, `g = u + s₁ − 1` repeats. -/
theorem best_tilt_far {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ)
      {γ η B τ b β Λ t ε₀ : ℝ}, Last.Shifted F → Last.Feasible r s F → h < s → 0 < h → h ≤ g → 2 ≤ g →
      Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε → E d (fun X => |Last.ind F X - half c X|) ≤ ε → ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η →
      Dir (dir d (Last.ind F)) τ → τ ≤ ε →
      0 < t → (h : ℝ) ≤ t → t / 2 ≤ h → t - h ≤ t * ε₀ / 2 → 0 < ε₀ → ε₀ ≤ 1 →
      (∀ j : ℕ, j ≤ n → |j / (n * t / (2 * t + ((g : ℝ) - h))) - 1| ≤ ε₀ →
        -∑ x ∈ univ.filter (fun x : Fin n => x.val < j), dir d (Last.ind F) x ≤ (1 - ε₀) * √((j : ℝ) * (1 - j / n))) → E d (fun X => |Last.ind F X - half (dir d (Last.ind F)) X|) ≤ ε →
      0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      0 < b → γ ≤ b → 4 * ((1 + ε₀ ^ 2 / 100) * lamT n h ((g : ℝ) - h)) ^ 2 ≤ b ^ 2 → 2 * (((1 + ε₀ ^ 2 / 100) * lamT n h ((g : ℝ) - h)) * τ) + (g : ℝ) / n ≤ b ^ 2 → (h : ℝ) * g / n ≤ b ^ 2 →
      0 < β → β ≤ 1 → 1 ≤ β * n → r * (β * n + 1) ≤ (n : ℝ) - h - g - r → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * b ^ 2 ≤ β → 384 * b ^ 2 ≤ p₀ →
      E d (Last.ind F) ≤ 1 / 2 - kap n d * ((n : ℝ) ^ 2 * ((1 + ε₀ ^ 2 / 100) * lamT n h ((g : ℝ) - h)) / (r * d * (n - d))) +
        C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2 +
          ((1 + ε₀ ^ 2 / 100) * lamT n h ((g : ℝ) - h)) * (τ + ((g : ℝ) - h) / n + √(pw (τ + θ + B)))) := by
  obtain ⟨C, ε, c₀, C1, ε0, hc₀, H⟩ := best_tilt_gen hr hp
  refine ⟨C, ε, C1, ε0, fun {n d h g s q θ} N F c γ η B τ b β Λ t ε₀ hs hf hhs h0 hhg g2 hc γ0 hγ hq hE hη ha hτ ht hTt hT2 hTe he0 he1 hfar hEa B0 hB b0 γb V M HG
    β0 β1 βn βk Λ0 hβ hpb => ?_⟩
  have hn : 0 < n := by exact_mod_cast N.n0
  have hhg' : (h : ℝ) ≤ g := by exact_mod_cast hhg
  have bound := H N F c hs hf hhs h0 hhg g2 hc γ0 hγ hq hE hη ha hτ (by unfold lamT; positivity)
    (by have := tilt_sum_le' (T := (h : ℝ)) (u := (g : ℝ) - h) hn ha.mono ha.sum ha.norm ht (by linarith) hTt hT2 hTe he0 he1 hfar
        unfold mpart; simpa only [mul_assoc] using this) hEa B0 hB b0 γb V M HG
    β0 β1 βn βk Λ0 hβ hpb
  have hd : 0 ≤ E d (famD F c) := E_nonneg fun X _ => by unfold famD; positivity
  linarith [mul_nonneg hc₀.le hd]

end Locate
