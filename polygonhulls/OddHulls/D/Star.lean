module

public import OddHulls.C.StarBound
public import OddHulls.D.Decagon

/-! The star bound with the exact effect of the loads of two groups. A group of mass `a`
that meets `f` adds at most `x a + y` for one of finitely many pairs `(x, y)` (chords of a convex function). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real Finset
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.C (Data Hub mop res ker mop_symm sine_zmod ker_res ang_pos sin_ang si_pos co_pos hub_len)

variable {k : ℕ} [NeZero k] {κ : ℝ} {N : Point → ℝ} {ν b₀ : ℝ} {G : AddSubgroup ℝ} {q extra : ℝ} {f : Point}
  {one : Prop} {X : ℝ} {W z : Fin k → ℝ} {i j : Fin k} {a b : ℝ}

/-- The two lines are neighbours. -/
def Adj (i j : ZMod k) : Prop := j = i + 1 ∨ i = j + 1

open Classical in
/-- The star bound with slopes `x₁, x₂` and mean price `v`. -/
def starVal (k : ℕ) (ν b₀ q x₁ x₂ : ℝ) (e : Prop) : ℝ :=
  let v := b₀ + (x₁ + x₂) / k
  ν * q + alpha k * q ^ 2 + q * v + (cos (ang k) / sin (ang k) * (x₁ ^ 2 + x₂ ^ 2) -
    (if e then x₁ * x₂ / sin (ang k) else 0) + k * tan (ang k / 2) * v ^ 2) / 2

theorem star_val (hk : 5 ≤ k) (H : Hub k κ N ν b₀) (hS : Data k κ N G q extra f one X W z i j a b) {x₁ x₂ : ℝ}
    (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (hx : i = j → x₂ = 0) :
    X ≤ extra + starVal k ν b₀ q x₁ x₂ (Adj (res k i) (res k j)) - x₁ * W i - x₂ * W j +
      corr N a (ray k κ i.val) f + corr N b (ray k κ j.val) f := by
  classical
  obtain ⟨A, hA, hM, hb₀, hN⟩ := H.hub W z hS.abs
  have hs := si_pos hk; have hc := co_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hk0 : (0 : ℝ) < k := by have : 0 < k := by omega
                               exact_mod_cast this
  have htan : 0 ≤ k * tan (ang k / 2) := by
    rw [tan_eq_sin_div_cos]; exact mul_nonneg hk0.le (div_nonneg hs.le hc.le)
  set i' := res k i; set j' := res k j
  have hij : i' = j' → x₂ = 0 := fun h => hx ((res k).injective h)
  set S : ZMod k → ℝ := fun p => (if p = i' then x₁ else 0) + if p = j' then x₂ else 0 with hSd
  have hS0 : ∀ p, 0 ≤ S p := fun p => by simp only [hSd]; split_ifs <;> linarith
  have sumS : ∀ g : ZMod k → ℝ, ∑ p, S p * g p = x₁ * g i' + x₂ * g j' := fun g => by
    simp [hSd, add_mul, sum_add_distrib, ite_mul]
  set W' : ZMod k → ℝ := fun d => W ((res k).symm d)
  have hW' : ∀ d, 0 ≤ W' d := fun d => hS.nonneg _
  have main := sine_zmod hk W' fun p => A p + S p
  have e1 : ∑ d, W' d = q := by simp only [W']; rw [Equiv.sum_comp (res k).symm W, hS.sum]
  have e2 : ∑ d, ∑ d', W' d * W' d' * ker k (d - d') =
      ∑ l, ∑ l', W l * W l' * |sin (((l.val : ℝ) - l'.val) * ang k)| := by
    rw [← Equiv.sum_comp (res k)]
    refine sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp (res k)]
    exact sum_congr rfl fun l' _ => by rw [ker_res hk]; simp [W']
  have e3 : ∑ d, (A d + S d) * W' d = ∑ l, A (res k l) * W l + (x₁ * W i + x₂ * W j) := by
    simp only [add_mul, sum_add_distrib, sumS]
    congr 1
    · rw [← Equiv.sum_comp (res k)]; simp [W']
    · simp [W', i', j']
  -- the quadratic part
  have one' : ∀ p : ZMod k, p + 1 ≠ p := fun p h => by
    have : (1 : ZMod k) = 0 := by simpa using h
    have h3 := congrArg ZMod.val this
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at h3; omega
  have quad : ∑ p, (A p + S p) * (2 * cos (ang k) * (A p + S p) - (A (p + 1) + S (p + 1)) - (A (p - 1) + S (p - 1))) ≤
      2 * cos (ang k) * (x₁ ^ 2 + x₂ ^ 2) - 2 * (if Adj i' j' then x₁ * x₂ else 0) := by
    have e : ∀ p, (A p + S p) * (2 * cos (ang k) * (A p + S p) - (A (p + 1) + S (p + 1)) - (A (p - 1) + S (p - 1))) =
        (A p + S p) * mop A p + A p * mop S p + S p * mop S p := fun p => by simp only [mop]; ring
    simp only [e, sum_add_distrib]
    have t1 : ∑ p, (A p + S p) * mop A p ≤ 0 :=
      sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hA p) (hS0 p)) (hM p)
    have t2 : ∑ p, A p * mop S p ≤ 0 := by
      rw [mop_symm]; exact sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (hS0 p) (hM p)
    have t3 : ∑ p, S p * mop S p ≤ 2 * cos (ang k) * (x₁ ^ 2 + x₂ ^ 2) - 2 * (if Adj i' j' then x₁ * x₂ else 0) := by
      rw [sumS]
      by_cases hij' : i' = j'
      · have h0 := hij hij'
        have s1 := hS0 (i' + 1); have s2 := hS0 (i' - 1)
        have : S i' = x₁ := by simp [hSd, h0]
        simp only [h0, mop, this]
        have := mul_nonneg h1 s1; have := mul_nonneg h1 s2
        simp; nlinarith
      · have a1 : S i' = x₁ := by simp [hSd, hij']
        have a2 : S j' = x₂ := by simp [hSd, Ne.symm hij']
        have b1 : ∀ p : ZMod k, 0 ≤ (if p = i' then x₁ else 0) := fun p => by split_ifs <;> linarith
        have b2 : ∀ p : ZMod k, 0 ≤ (if p = j' then x₂ else 0) := fun p => by split_ifs <;> linarith
        have key : Adj i' j' → x₂ ≤ S (i' + 1) + S (i' - 1) ∧ x₁ ≤ S (j' + 1) + S (j' - 1) := by
          rintro (h | h)
          · have c1 : S (i' + 1) = x₂ := by simp [hSd, h, one']
            have c2 : S (j' - 1) = x₁ := by
              have : j' - 1 = i' := by rw [h]; ring
              rw [this, a1]
            have := hS0 (i' - 1); have := hS0 (j' + 1); constructor <;> linarith
          · have c1 : S (j' + 1) = x₁ := by rw [← h, a1]
            have c2 : S (i' - 1) = x₂ := by
              have : i' - 1 = j' := by rw [h]; ring
              rw [this, a2]
            have := hS0 (i' + 1); have := hS0 (j' - 1); constructor <;> linarith
        simp only [mop, a1, a2]
        split_ifs with h
        · obtain ⟨k1, k2⟩ := key h
          have := mul_le_mul_of_nonneg_left k1 h1; have := mul_le_mul_of_nonneg_left k2 h2
          nlinarith
        · have := mul_nonneg h1 (add_nonneg (hS0 (i' + 1)) (hS0 (i' - 1)))
          have := mul_nonneg h2 (add_nonneg (hS0 (j' + 1)) (hS0 (j' - 1)))
          nlinarith
    linarith
  -- the mean
  set v := (∑ p, (A p + S p)) / k with hv
  have hv0 : 0 ≤ v := div_nonneg (sum_nonneg fun p _ => add_nonneg (hA p) (hS0 p)) hk0.le
  have hv1 : v ≤ b₀ + (x₁ + x₂) / k := by
    have := sumS fun _ => 1
    simp only [mul_one] at this
    rw [hv, sum_add_distrib, this, add_div]
    have : (∑ p, A p) / k ≤ b₀ := by rw [div_le_iff₀ hk0]; linarith
    linarith
  have hq0 : 0 ≤ q := e1 ▸ sum_nonneg fun p _ => hW' p
  have p1 := mul_le_mul_of_nonneg_left hv1 hq0
  have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv1 2) htan
  have p3 := div_le_div_of_nonneg_right quad (show 0 ≤ 2 * sin (ang k) by positivity)
  have p4 : (2 * cos (ang k) * (x₁ ^ 2 + x₂ ^ 2) - 2 * (if Adj i' j' then x₁ * x₂ else 0)) / (2 * sin (ang k)) =
      cos (ang k) / sin (ang k) * (x₁ ^ 2 + x₂ ^ 2) - (if Adj i' j' then x₁ * x₂ / sin (ang k) else 0) := by
    split_ifs <;> field_simp <;> ring
  rw [p4] at p3
  rw [e1, e2, e3] at main
  have hle := hS.le
  rw [hS.rays H] at hle
  unfold starVal
  dsimp only
  linarith

/-! ### Groups that meet `f` -/

/-- `corr` is convex in the mass. -/
theorem corr_convex (hN : Gauge N) (d f : Point) {a₀ a₁ r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s = 1) :
    corr N (r * a₀ + s * a₁) d f ≤ r * corr N a₀ d f + s * corr N a₁ d f := by
  have e : ∀ a : ℝ, |det (a • d) f| = |a * det d f| := fun a => by congr 1; simp [det]; ring
  have key : ∀ g : Point, N ((r * a₀ + s * a₁) • d + g) ≤ r * N (a₀ • d + g) + s * N (a₁ • d + g) := fun g => by
    have : (r * a₀ + s * a₁) • d + g = r • (a₀ • d + g) + s • (a₁ • d + g) := by
      nth_rewrite 1 [← one_smul ℝ g]; rw [← h]; module
    rw [this]
    refine (hN.1 _ _).trans ?_
    rw [hN.2, hN.2, abs_of_nonneg hr, abs_of_nonneg hs]
  have k1 := key f; have k2 := key (-f)
  simp only [← sub_eq_add_neg] at k2
  have m0 := le_max_left (N (a₀ • d + f)) (N (a₀ • d - f)); have m0' := le_max_right (N (a₀ • d + f)) (N (a₀ • d - f))
  have m1 := le_max_left (N (a₁ • d + f)) (N (a₁ • d - f)); have m1' := le_max_right (N (a₁ • d + f)) (N (a₁ • d - f))
  have := mul_le_mul_of_nonneg_left m0 hr; have := mul_le_mul_of_nonneg_left m0' hr
  have := mul_le_mul_of_nonneg_left m1 hs; have := mul_le_mul_of_nonneg_left m1' hs
  have hm : max (N ((r * a₀ + s * a₁) • d + f)) (N ((r * a₀ + s * a₁) • d - f)) ≤
      r * max (N (a₀ • d + f)) (N (a₀ • d - f)) + s * max (N (a₁ • d + f)) (N (a₁ • d - f)) :=
    max_le (by linarith) (by linarith)
  have hd : |(r * a₀ + s * a₁) * det d f| ≤ r * |a₀ * det d f| + s * |a₁ * det d f| := by
    rw [show (r * a₀ + s * a₁) * det d f = r * (a₀ * det d f) + s * (a₁ * det d f) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul r, abs_mul s, abs_of_nonneg hr, abs_of_nonneg hs]
  simp only [corr, e]; linarith

theorem corr_zero (hN : Gauge N) (d f : Point) : corr N 0 d f = N f := OddHulls.C.corr_zero hN d f

/-- Two groups on one line: move all mass into one of them. -/
theorem corr_merge (hN : Gauge N) (d f : Point) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    corr N a d f + corr N b d f ≤ corr N (a + b) d f + N f := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    rw [h1, h2, add_zero, corr_zero hN]
  · have e1 := corr_convex hN d f (a₀ := a + b) (a₁ := 0) (div_nonneg ha h.le) (div_nonneg hb h.le) (by field_simp)
    have e2 := corr_convex hN d f (a₀ := a + b) (a₁ := 0) (div_nonneg hb h.le) (div_nonneg ha h.le) (by field_simp; ring)
    rw [mul_zero, add_zero, div_mul_cancel₀ _ h.ne', corr_zero hN] at e1 e2
    have : a / (a + b) + b / (a + b) = 1 := by field_simp
    have h3 : (a / (a + b) + b / (a + b)) * (corr N (a + b) d f + N f) = corr N (a + b) d f + N f := by rw [this, one_mul]
    linarith

/-- The pairs `(x, y)` in `P` cover the group on the line `d`. -/
def Covers (N : Point → ℝ) (d f : Point) (P : List (ℝ × ℝ)) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ p ∈ P, 0 ≤ p.1 ∧ corr N a d f ≤ p.1 * a + p.2

/-- **Star bound.** Either one group, or two groups on different lines. -/
theorem star_le (hk : 5 ≤ k) (H : Hub k κ N ν b₀) (hS : Star k κ N G q extra f one X) {P : ZMod k → List (ℝ × ℝ)}
    (hP : ∀ i : ℤ, Covers N (ray k κ i) f (P i)) {Y : ℝ}
    (h1 : ∀ i, ∀ p ∈ P i, extra + starVal k ν b₀ q p.1 0 False + p.2 + N f ≤ Y)
    (h2 : ¬ one → ∀ i j, i ≠ j → ∀ p ∈ P i, ∀ p' ∈ P j,
      extra + starVal k ν b₀ q p.1 p'.1 (Adj i j) + p.2 + p'.2 ≤ Y) : X ≤ Y := by
  obtain ⟨W, z, i, j, a, b, hS⟩ := OddHulls.C.data_of_star hS
  have hN := H.gauge
  have single : ∀ x : ℝ, ∀ e : Prop, starVal k ν b₀ q x 0 e = starVal k ν b₀ q x 0 False := fun x e => by
    unfold starVal; simp
  have hPi := hP i.val; have hPj := hP j.val
  have ei : ((i.val : ℤ) : ZMod k) = res k i := by simp [res]
  have ej : ((j.val : ℤ) : ZMod k) = res k j := by simp [res]
  rw [ei] at hPi; rw [ej] at hPj
  by_cases hij : i = j
  · subst hij
    obtain ⟨p, hp, hp0, hc⟩ := hPi (a + b) (add_nonneg hS.a0 hS.b0)
    have key := star_val hk H hS hp0 le_rfl (fun _ => rfl)
    rw [single] at key
    have := corr_merge hN (ray k κ i.val) f hS.a0 hS.b0
    have := mul_le_mul_of_nonneg_left (hS.hij rfl) hp0
    have := h1 _ p hp
    linarith
  · obtain ⟨p, hp, hp0, hc⟩ := hPi a hS.a0
    by_cases ho : one
    · have key := star_val hk H hS hp0 le_rfl (fun h => absurd h hij)
      rw [single] at key
      have hb := hS.one ho
      rw [hb, corr_zero hN] at key
      have := mul_le_mul_of_nonneg_left hS.ha hp0
      have := h1 _ p hp
      linarith
    · obtain ⟨p', hp', hp0', hc'⟩ := hPj b hS.b0
      have key := star_val hk H hS hp0 hp0' (fun h => absurd h hij)
      have := mul_le_mul_of_nonneg_left hS.ha hp0
      have := mul_le_mul_of_nonneg_left hS.hb hp0'
      have := h2 ho _ _ (fun h => hij ((res k).injective h)) p hp p' hp'
      linarith

end OddHulls.D
