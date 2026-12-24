module

public import OddHulls.A.Corners
public import Chains.Levers

/-! The sides of a convex polygon turn through `2π`. Lifts of hull normals and of corner indices. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)
open EvenHulls.Fan (turn Positive)

/-- A side of a convex polygon has all corners on its left. -/
theorem side_left {Q : ℕ → Point} {M : ℕ} (hQ : Positive Q M) (hc : Q M = Q 0) {g j : ℕ} (hg : g < M) (hj : j < M) :
    0 ≤ turn (Q g) (Q (g + 1)) (Q j) := by
  rcases Nat.lt_or_ge (g + 1) M with h | h
  · rcases lt_trichotomy j g with h' | rfl | h'
    · rw [EvenHulls.Fan.cyclic, EvenHulls.Fan.cyclic]; exact (hQ j g (g + 1) h' (by omega) h).le
    · simp
    · rcases Nat.eq_or_lt_of_le h' with h'' | h''
      · rw [← h'']; simp
      · exact (hQ g (g + 1) j (by omega) h'' hj).le
  · obtain rfl : M = g + 1 := by omega
    rw [hc, EvenHulls.Fan.cyclic]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | h1
      · simp
      · exact (hQ 0 j g h0 h1 (by omega)).le

theorem left_strict {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) {F : Point} (h : 0 < det (ρ • unit x) F) :
    ∃ α σ : ℝ, 0 < σ ∧ 0 < α ∧ α < π ∧ F = σ • unit (x + α) := by
  obtain ⟨α, σ, h1, h2, h3, rfl⟩ := Chains.polar_left hρ x h
  refine ⟨α, σ, h1, h2.lt_of_ne fun h0 => ?_, h3, rfl⟩
  have h : 0 < Chains.det (ρ • Chains.unit x) (σ • Chains.unit (x + α)) := h
  rw [Chains.det_unit, ← h0] at h; simp at h

theorem det_smul_unit (ρ σ x y : ℝ) : det (ρ • unit x) (σ • unit y) = ρ * σ * sin (y - x) := Chains.det_unit ρ σ x y

theorem sin_of_det {ρ σ x y : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h : 0 < det (ρ • unit x) (σ • unit y)) : 0 < sin (y - x) := by
  rw [det_smul_unit] at h; exact (mul_pos_iff_of_pos_left (mul_pos hρ hσ)).mp h

/-- The sides of a closed convex polygon turn once around. -/
theorem turning {Q : ℕ → Point} {M : ℕ} (h3 : 3 ≤ M) (hQ : Positive Q M) (hc : Q M = Q 0) :
    ∃ θ ℓ : ℕ → ℝ, (∀ g < M, 0 < ℓ g ∧ Q (g + 1) - Q g = ℓ g • unit (θ g)) ∧
      (∀ g < M, θ g < θ (g + 1) ∧ θ (g + 1) < θ g + π) ∧ θ M = θ 0 + 2 * π := by
  have hpi := pi_pos
  have hD : ∀ i j, 1 ≤ i → i < j → j < M → 0 < det (Q i - Q 0) (Q j - Q 0) := fun i j h1 h2 h3 =>
    hQ 0 i j (by omega) h2 h3
  obtain ⟨ρ, hρ, φ, -, -, e1⟩ := Chains.polar (F := Q 1 - Q 0) (by
    intro h; have := hD 1 2 le_rfl (by omega) (by omega); rw [h] at this; simp [det] at this)
  have hA : ∀ j, ∃ α σ : ℝ, 1 ≤ j → j < M → 0 < σ ∧ 0 ≤ α ∧ α < π ∧ (2 ≤ j → 0 < α) ∧ (j = 1 → α = 0) ∧
      Q j - Q 0 = σ • unit (φ + α) := by
    intro j
    by_cases h1 : j = 1
    · subst h1
      exact ⟨0, ρ, fun _ _ => ⟨hρ, le_rfl, hpi, by omega, fun _ => rfl, by rw [add_zero]; exact e1⟩⟩
    · by_cases h2 : 2 ≤ j ∧ j < M
      · have := hD 1 j le_rfl (by omega) h2.2
        rw [e1] at this
        obtain ⟨α, σ, a1, a2, a3, a4⟩ := left_strict hρ φ this
        exact ⟨α, σ, fun _ _ => ⟨a1, a2.le, a3, fun _ => a2, fun h => absurd h h1, a4⟩⟩
      · exact ⟨0, 0, fun _ _ => by omega⟩
  choose A S hA using hA
  have mono : ∀ i j, 1 ≤ i → i < j → j < M → A i < A j := by
    intro i j h1 h2 h3
    obtain ⟨a1, a2, a3, -, -, a5⟩ := hA i h1 (by omega)
    obtain ⟨b1, b2, b3, -, -, b5⟩ := hA j (by omega) h3
    by_contra! hn
    have := hD i j h1 h2 h3
    rw [a5, b5] at this
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)) (not_le.mpr (sin_of_det a1 b1 this))
  have hB : ∀ g, ∃ β l : ℝ, 1 ≤ g → g + 1 < M → 0 < l ∧ A (g + 1) < β ∧ β < A g + π ∧
      Q (g + 1) - Q g = l • unit (φ + β) := by
    intro g
    by_cases h : 1 ≤ g ∧ g + 1 < M
    · obtain ⟨a1, a2, a3, a4, -, a5⟩ := hA g h.1 (by omega)
      obtain ⟨b1, b2, b3, b4, -, b5⟩ := hA (g + 1) (by omega) h.2
      have hd := hD g (g + 1) h.1 (by omega) h.2
      have c1 : 0 < det (Q (g + 1) - Q 0) (Q (g + 1) - Q g) := by
        convert hd using 1; simp [det]; ring
      have c2 : 0 < det (Q g - Q 0) (Q (g + 1) - Q g) := by
        convert hd using 1; simp [det]; ring
      rw [b5] at c1
      obtain ⟨α, l, l0, α0, α1, hl⟩ := left_strict b1 _ c1
      rw [a5, hl] at c2
      have hs := sin_of_det a1 l0 c2
      refine ⟨A (g + 1) + α, l, fun _ _ => ⟨l0, by linarith, ?_, by rw [hl, add_assoc]⟩⟩
      by_contra! hn
      have : 0 ≤ sin (φ + A (g + 1) + α - (φ + A g) - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B L hB using hB
  let θ : ℕ → ℝ := fun g => φ + if g = 0 then 0 else if g + 1 < M then B g else if g + 1 = M then A g + π else 2 * π
  have t0 : θ 0 = φ := by simp [θ]
  have t1 : ∀ g, 1 ≤ g → g + 1 < M → θ g = φ + B g := fun g h1 h2 => by simp [θ, h2, show g ≠ 0 by omega]
  have t2 : ∀ g, 1 ≤ g → g + 1 = M → θ g = φ + (A g + π) := fun g h1 h2 => by simp [θ, h2, show g ≠ 0 by omega]
  have t3 : θ M = φ + 2 * π := by simp [θ, show M ≠ 0 by omega]
  refine ⟨θ, fun g => if g = 0 then ρ else if g + 1 < M then L g else S g, ?_, ?_, by rw [t3, t0]⟩
  · intro g hg
    rcases Nat.eq_zero_or_pos g with rfl | h0
    · rw [t0]; simpa using ⟨hρ, e1⟩
    · rcases Nat.lt_or_ge (g + 1) M with h | h
      · obtain ⟨b1, -, -, b2⟩ := hB g h0 h
        rw [t1 g h0 h]; simp only [h0.ne', h, ite_true, ite_false]; exact ⟨b1, b2⟩
      · obtain rfl : M = g + 1 := by omega
        obtain ⟨a1, -, -, -, -, a5⟩ := hA g h0 hg
        rw [t2 g h0 rfl]; simp only [h0.ne', lt_irrefl, ite_false]
        refine ⟨a1, ?_⟩
        rw [hc, ← add_assoc, unit_add_pi, smul_neg, ← a5]; abel
  · intro g hg
    rcases Nat.eq_zero_or_pos g with rfl | h0
    · obtain ⟨-, a2, a3, a4, -, -⟩ := hA 2 (by omega) (by omega)
      obtain ⟨-, b2, b3, b4, b5, -⟩ := hA 1 (by omega) (by omega)
      rw [t0]
      rcases Nat.lt_or_ge 2 M with h | h
      · obtain ⟨-, c1, c2, -⟩ := hB 1 le_rfl h
        rw [zero_add, t1 1 le_rfl h, b5 rfl] at *
        have := a4 le_rfl
        constructor <;> linarith
      · omega
    · rcases Nat.lt_or_ge (g + 1) M with h | h
      · obtain ⟨l0, c1, c2, c3⟩ := hB g h0 h
        rw [t1 g h0 h]
        rcases Nat.lt_or_ge (g + 1 + 1) M with h' | h'
        · obtain ⟨l1, d1, d2, d3⟩ := hB (g + 1) (by omega) h'
          rw [t1 _ (by omega) h']
          have hs : 0 < det (Q (g + 1) - Q g) (Q (g + 1 + 1) - Q (g + 1)) := by
            have := hQ g (g + 1) (g + 1 + 1) (by omega) (by omega) h'
            convert this using 1; simp [turn, det]; ring
          rw [c3, d3] at hs
          have hs := sin_of_det l0 l1 hs
          have m1 := mono g (g + 1) h0 (by omega) h
          have m2 := mono (g + 1) (g + 2) (by omega) (by omega) h'
          constructor
          · by_contra! hn
            exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
              (not_le.mpr hs)
          · linarith
        · rw [t2 _ (by omega) (by omega)]
          have := mono g (g + 1) h0 (by omega) h
          constructor <;> linarith
      · obtain rfl : M = g + 1 := by omega
        rw [t2 g h0 rfl, t3]
        have := (hA g h0 hg).2
        constructor <;> linarith [this.2.2.1 (by omega), this.2.1]

variable {k n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ}

/-- Outer normals `ν g` of the hull sides, and corner indices `q g ≡ p g` close to both adjacent normals. -/
theorem normals (hk : 5 ≤ k) {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p) :
    ∃ (ν ℓ : ℕ → ℝ) (q : ℕ → ℤ),
      (∀ g < M, 0 < ℓ g ∧ corner k P x p (g + 1) - corner k P x p g = ℓ g • unit (ν g + π / 2)) ∧
      (∀ g < M, ν g < ν (g + 1) ∧ ν (g + 1) < ν g + π) ∧ ν M = ν 0 + 2 * π ∧
      (∀ g ≤ M, q g ≡ p g [ZMOD 2 * k]) ∧ q M = q 0 + 2 * k ∧
      (∀ g < M, |q g * ang k - ν g| ≤ ang k ∧ |q (g + 1) * ang k - ν g| ≤ ang k) ∧
      ∀ g < M, ∀ z ∈ hull k P σ, dot (unit (ν g)) z ≤ dot (unit (ν g)) (corner k P x p g) := by
  have h3 := C.three
  have hpi := pi_pos
  obtain ⟨h0, ht, _, _, _, _, _, hr, _⟩ := ang_facts hk
  have hc : corner k P x p M = corner k P x p 0 := by unfold corner; rw [C.closed.1, C.closed.2]
  obtain ⟨θ, ℓ, hs, hm, he⟩ := turning h3 C.convex hc
  set ν : ℕ → ℝ := fun g => θ g - π / 2 with hν
  have sup : ∀ g < M, ∀ z ∈ hull k P σ, dot (unit (ν g)) z ≤ dot (unit (ν g)) (corner k P x p g) := by
    intro g hg z hz
    rw [← C.hull] at hz
    have := EvenHulls.Fan.support (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := hz; exact side_left C.convex hc hg hj) hz
    rw [turn, (hs g hg).2] at this
    have h1 := (hs g hg).1
    have e : det (ℓ g • unit (θ g)) (z - corner k P x p g) =
        ℓ g * (dot (unit (ν g)) (corner k P x p g) - dot (unit (ν g)) z) := by
      simp only [hν, det, dot, unit, cos_sub_pi_div_two, sin_sub_pi_div_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]; ring
    rw [e] at this
    linarith [(mul_nonneg_iff_of_pos_left h1).mp this]
  have eqv : ∀ g < M, dot (unit (ν g)) (corner k P x p (g + 1)) = dot (unit (ν g)) (corner k P x p g) := by
    intro g hg
    have := (hs g hg).2
    rw [sub_eq_iff_eq_add.mp this]
    simp only [hν, dot, unit, cos_sub_pi_div_two, sin_sub_pi_div_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_add, Prod.snd_add]; ring
  -- a corner that is maximal in a direction has its index close to that direction
  have near : ∀ g ≤ M, ∀ φ, (∀ z ∈ hull k P σ, dot (unit φ) z ≤ dot (unit φ) (corner k P x p g)) →
      ∃ q : ℤ, q ≡ p g [ZMOD 2 * k] ∧ |q * ang k - φ| ≤ ang k := by
    intro g hg φ h
    obtain ⟨q, h1, h2, -⟩ := Chains.near_lift hk (p g) φ (by
      intro l hl
      have := h _ (tile_hull (x g) (vert_mem (P (x g)) (show (l - σ (x g)) % 2 = 1 by have := C.index g hg; omega)))
      have e : ∀ y : ℝ, dot (unit φ) (P (x g) + rad k • unit y) = dot (unit φ) (P (x g)) + rad k * cos (y - φ) := by
        intro y; simp only [dot, unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_sub]
        ring
      rw [corner, e, e] at this
      exact le_of_mul_le_mul_left (by linarith) hr)
    exact ⟨q, h1, h2⟩
  have hq : ∀ g, ∃ q : ℤ, g < M → q ≡ p g [ZMOD 2 * k] ∧ |q * ang k - ν g| ≤ ang k := fun g => by
    by_cases hg : g < M
    · obtain ⟨q, h⟩ := near g hg.le _ (sup g hg); exact ⟨q, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose q hq using hq
  let q' : ℕ → ℤ := fun g => if g < M then q g else q 0 + 2 * k
  have q1 : ∀ g < M, q' g = q g := fun g hg => by simp [q', hg]
  have q2 : q' M = q 0 + 2 * k := by simp [q']
  have hq' : ∀ g ≤ M, q' g ≡ p g [ZMOD 2 * k] := by
    intro g hg
    rcases hg.lt_or_eq with h | rfl
    · rw [q1 g h]; exact (hq g h).1
    · rw [q2, C.closed.2]; simpa [Int.ModEq] using (hq 0 (by omega)).1
  have hν' : ∀ g ≤ M, |q' g * ang k - ν g| ≤ ang k := by
    intro g hg
    rcases hg.lt_or_eq with h | rfl
    · rw [q1 g h]; exact (hq g h).2
    · rw [q2, show ((q 0 + 2 * k : ℤ) : ℝ) * ang k - ν g = q 0 * ang k - ν 0 by
        simp only [hν, he]; push_cast; linear_combination 2 * Chains.k_ang hk]
      exact (hq 0 (by omega)).2
  refine ⟨ν, ℓ, q', fun g hg => ⟨(hs g hg).1, by rw [(hs g hg).2]; simp [hν]⟩, fun g hg => ?_, ?_, hq', ?_, ?_, sup⟩
  · have := hm g hg; simp only [hν]; constructor <;> linarith
  · simp only [hν, he]; ring
  · rw [q2, q1 0 (by omega)]
  · intro g hg
    refine ⟨hν' g hg.le, ?_⟩
    obtain ⟨l, h1, h2⟩ := near (g + 1) hg (ν g) (fun z hz => by rw [eqv g hg]; exact sup g hg z hz)
    have h4 := hν' (g + 1) hg
    have h5 := hm g hg
    obtain ⟨w, hw⟩ := (h1.trans (hq' (g + 1) hg).symm).dvd
    have hw' : (q' (g + 1) : ℝ) * ang k - l * ang k = w * (2 * π) := by
      have : (q' (g + 1) : ℝ) - l = 2 * k * w := by exact_mod_cast hw
      linear_combination ang k * this + 2 * w * Chains.k_ang hk
    rw [abs_le] at h2 h4
    have hw0 : w = 0 := by
      have a1 : (w : ℝ) < 1 := by
        by_contra! h; nlinarith [h5.1, h5.2, show ν (g + 1) - ν g = θ (g + 1) - θ g by simp [hν]]
      have a2 : (-1 : ℝ) < w := by
        by_contra! h; nlinarith [h5.1, h5.2, show ν (g + 1) - ν g = θ (g + 1) - θ g by simp [hν]]
      have a1 : w < 1 := by exact_mod_cast a1
      have a2 : -1 < w := by exact_mod_cast a2
      omega
    have : q' (g + 1) = l := by rw [hw0] at hw; omega
    rw [this, abs_le]; exact h2

end OddHulls.A
