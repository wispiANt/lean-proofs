module

public import Chains.Main

/-! Outer normals of a strictly convex polygon, lifted to one interval below the normal of the base, and the lifted
vertex indices of a best polygon. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (Point det turn unit J Normal ang rad centre pos Corner Label nth Best Base Edge Levers)

theorem det_J (ρ σ x y : ℝ) : det (ρ • J (unit x)) (σ • J (unit y)) = ρ * σ * sin (y - x) := by
  simp only [det, J, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_sub]; ring

/-- A vector to the left of `J (unit a)` has its own angle in `(a, a + π)`. -/
theorem polar_pos {a : ℝ} {F : Point} (h : 0 < det (J (unit a)) F) :
    ∃ σ x : ℝ, 0 < σ ∧ a < x ∧ x < a + π ∧ F = σ • J (unit x) := by
  have e : J (unit a) = (1 : ℝ) • unit (a + π / 2) := by simp [J, unit, cos_add_pi_div_two, sin_add_pi_div_two]
  rw [e] at h
  obtain ⟨α, σ, h1, h2, h3, h4⟩ := Chains.polar_left one_pos _ h
  refine ⟨σ, a + α, h1, ?_, by linarith, ?_⟩
  · refine lt_of_le_of_ne (by linarith) fun h5 => ?_
    have : α = 0 := by linarith
    rw [h4, this, Chains.det_unit] at h
    simp at h
  · rw [h4, show a + π / 2 + α = a + α + π / 2 by ring]
    simp [J, unit, cos_add_pi_div_two, sin_add_pi_div_two]

theorem pos_of_sin {x : ℝ} (h1 : -π ≤ x) (h2 : 0 < sin x) : 0 < x := by
  by_contra! h; exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le h h1) (not_le.mpr h2)

/-- The normals of the edges increase inside `(ν - 2π, ν)`, `ν` the normal of the base. -/
theorem convex_normals {P : ℕ → Point} {n : ℕ} (hn : 2 ≤ n)
    (H : ∀ i j l, i < j → j < l → l ≤ n → 0 < turn (P i) (P j) (P l)) {ν : ℝ} (hν : Normal (P n) (P 0) ν) :
    ∃ ψ : ℕ → ℝ, (∀ i < n, Normal (P i) (P (i + 1)) (ψ i) ∧ ν - 2 * π < ψ i ∧ ψ i < ν) ∧
      (∀ i, i + 1 < n → ψ i < ψ (i + 1) ∧ ψ (i + 1) < ψ i + π) ∧ ψ 0 < ν - π ∧ ν - π < ψ (n - 1) := by
  obtain ⟨ρ, hρ, e0⟩ := hν
  have hpi := pi_pos
  -- chords from the first corner
  have ch : ∀ j, ∃ σ x : ℝ, 1 ≤ j → j ≤ n → 0 < σ ∧ P j - P 0 = σ • J (unit x) ∧ ν - 2 * π < x ∧ x ≤ ν - π ∧
      (x = ν - π ↔ j = n) := by
    intro j
    by_cases h1 : 1 ≤ j ∧ j ≤ n
    · rcases h1.2.eq_or_lt with rfl | h2
      · refine ⟨ρ, ν - π, fun _ _ => ⟨hρ, ?_, by linarith, le_rfl, by simp⟩⟩
        have : P j - P 0 = -(P 0 - P j) := by abel
        rw [this, e0]
        simp [J, unit, cos_sub_pi, sin_sub_pi]
      · have h3 := H 0 j n (by omega) h2 le_rfl
        have h4 : turn (P 0) (P j) (P n) = ρ * det (J (unit (ν - 2 * π))) (P j - P 0) := by
          have q1 := congrArg Prod.fst e0
          have q2 := congrArg Prod.snd e0
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, J, unit] at q1 q2
          simp only [turn, det, J, unit, cos_sub_two_pi, sin_sub_two_pi, Prod.fst_sub, Prod.snd_sub]
          linear_combination ((P j).2 - (P 0).2) * q1 - ((P j).1 - (P 0).1) * q2
        rw [h4] at h3
        obtain ⟨σ, x, h5, h6, h7, h8⟩ := polar_pos ((mul_pos_iff_of_pos_left hρ).mp h3)
        exact ⟨σ, x, fun _ _ => ⟨h5, h8, h6, by linarith, fun h => by linarith, fun h => by omega⟩⟩
    · exact ⟨0, 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose σ χ hχ using ch
  have χmono : ∀ j, 1 ≤ j → j + 1 ≤ n → χ j < χ (j + 1) := by
    intro j h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hχ j h1 (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hχ (j + 1) (by omega) h2
    have h3 := H 0 j (j + 1) (by omega) (by omega) h2
    rw [turn, a2, b2, det_J, mul_pos_iff_of_pos_left (mul_pos a1 b1)] at h3
    linarith [pos_of_sin (by linarith) h3]
  have ed : ∀ j, ∃ x : ℝ, 1 ≤ j → j + 1 ≤ n → Normal (P j) (P (j + 1)) x ∧ χ (j + 1) < x ∧ x < χ j + π := by
    intro j
    by_cases h1 : 1 ≤ j ∧ j + 1 ≤ n
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hχ j h1.1 (by omega)
      obtain ⟨b1, b2, b3, b4, b5⟩ := hχ (j + 1) (by omega) h1.2
      have h3 := H 0 j (j + 1) (by omega) (by omega) h1.2
      have h4 : turn (P 0) (P j) (P (j + 1)) = det (P j - P 0) (P (j + 1) - P j) := by
        simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
      have h5 : turn (P 0) (P j) (P (j + 1)) = det (P (j + 1) - P 0) (P (j + 1) - P j) := by
        simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
      have h6 : ∀ (s : ℝ) (u v : Point), det (s • u) v = s * det u v := fun s u v => by simp [det]; ring
      rw [h4, a2, h6, mul_pos_iff_of_pos_left a1] at h3
      obtain ⟨s, x, q1, q2, q3, q4⟩ := polar_pos h3
      have h7 := H 0 j (j + 1) (by omega) (by omega) h1.2
      rw [h5, b2, q4, det_J, mul_pos_iff_of_pos_left (mul_pos b1 q1)] at h7
      have := χmono j h1.1 h1.2
      exact ⟨x, fun _ _ => ⟨⟨s, q1, q4⟩, by linarith [pos_of_sin (by linarith) h7], q3⟩⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose ψ hψ using ed
  obtain ⟨c1, c2, c3, c4, c5⟩ := hχ 1 le_rfl (by omega)
  have c6 : χ 1 < ν - π := lt_of_le_of_ne c4 fun h => by have := c5.mp h; omega
  -- a common description of all edges
  have key : ∀ i < n, Normal (P i) (P (i + 1)) (if i = 0 then χ 1 else ψ i) ∧
      χ (i + 1) ≤ (if i = 0 then χ 1 else ψ i) ∧ (if i = 0 then χ 1 else ψ i) < ν ∧
      (1 ≤ i → (if i = 0 then χ 1 else ψ i) < χ i + π) ∧ (1 ≤ i → χ (i + 1) < (if i = 0 then χ 1 else ψ i)) := by
    intro i hi
    split_ifs with h
    · subst h; exact ⟨⟨_, c1, c2⟩, le_rfl, by linarith, by omega, by omega⟩
    · obtain ⟨d1, d2, d3⟩ := hψ i (by omega) (by omega)
      have := (hχ i (by omega) hi.le).2.2.2.1
      exact ⟨d1, d2.le, by linarith, fun _ => d3, fun _ => d2⟩
  refine ⟨fun i => if i = 0 then χ 1 else ψ i, fun i hi => ?_, fun i hi => ?_, by simpa using c6, ?_⟩
  · obtain ⟨k1, k2, k3, _⟩ := key i hi
    exact ⟨k1, by linarith [(hχ (i + 1) (by omega) (by omega)).2.2.1], k3⟩
  · obtain ⟨⟨s, s1, s2⟩, k2, k3, k4, _⟩ := key i (by omega)
    obtain ⟨⟨s', s1', s2'⟩, l2, l3, l4, l5⟩ := key (i + 1) hi
    have h3 := H i (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
    have h4 : turn (P i) (P (i + 1)) (P (i + 1 + 1)) = det (P (i + 1) - P i) (P (i + 1 + 1) - P (i + 1)) := by
      simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
    rw [h4, s2, s2', det_J, mul_pos_iff_of_pos_left (mul_pos s1 s1')] at h3
    have h5 := χmono (i + 1) (by omega) (by omega)
    have h6 := l4 (by omega)
    dsimp only
    refine ⟨?_, by linarith⟩
    have h7 : -π ≤ (if i + 1 = 0 then χ 1 else ψ (i + 1)) - if i = 0 then χ 1 else ψ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [ite_true] at *; linarith
      · linarith [k4 hi0, χmono i hi0 (by omega)]
    linarith [pos_of_sin h7 h3]
  · have h1 := (key (n - 1) (by omega)).2.2.2.2 (by omega)
    rw [Nat.sub_add_cancel (by omega), ((hχ n (by omega) le_rfl).2.2.2.2).mpr rfl] at h1
    exact h1

/-- Two normals of one edge inside an open interval of length `2π` are equal. -/
theorem normal_unique {p q : Point} {x y a : ℝ} (h1 : Normal p q x) (h2 : Normal p q y) (hx : a < x)
    (hx' : x < a + 2 * π) (hy : a < y) (hy' : y < a + 2 * π) : x = y := by
  obtain ⟨ρ, hρ, e1⟩ := h1
  obtain ⟨σ, hσ, e2⟩ := h2
  rw [e1] at e2
  have q1 := congrArg Prod.fst e2
  have q2 := congrArg Prod.snd e2
  simp only [J, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at q1 q2
  have h3 : ρ * cos (x - y) = σ := by
    rw [cos_sub]; linear_combination cos y * q2 - sin y * q1 + σ * sin_sq_add_cos_sq y
  have h4 : ρ * sin (x - y) = 0 := by rw [sin_sub]; linear_combination -sin y * q2 - cos y * q1
  have h5 := (mul_eq_zero.mp h4).resolve_left hρ.ne'
  have h6 : 0 < cos (x - y) := by
    by_contra! h; nlinarith
  have h7 : cos (x - y) = 1 := by nlinarith [sin_sq_add_cos_sq (x - y)]
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h7
  linarith

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

/-- `z` is the highest corner of its cell in direction `ψ`: its index can be lifted to within `t` of `ψ`. -/
theorem corner_lift (hk : 5 ≤ k) {p q : Point} {ψ : ℝ} (hn : Normal p q ψ) {x : ℕ} {i : ℤ}
    (e : det (q - p) (pos k h (x, i) - p) = 0)
    (H : ∀ j : ℤ, (j - i) % 2 = 0 → 0 ≤ turn p q (pos k h (x, j))) :
    ∃ g : ℤ, g ≡ i [ZMOD 2 * k] ∧ |g * ang k - ψ| ≤ ang k := by
  obtain ⟨ρ, hρ, e1⟩ := hn
  have hr := (Chains.ang_facts hk).2.2.2.2.2.2.2.1
  obtain ⟨g, h1, h2, _⟩ := Chains.near_lift hk i ψ fun j hj => by
    have h3 := H j hj
    have h4 : turn p q (pos k h (x, j)) = ρ * rad k * (cos (i * ang k - ψ) - cos (j * ang k - ψ)) := by
      rw [turn, show det (q - p) (pos k h (x, j) - p) = det (q - p) (pos k h (x, j) - p) -
        det (q - p) (pos k h (x, i) - p) by rw [e, sub_zero], e1]
      simp only [det, J, pos, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_add, Prod.snd_add, cos_sub]
      ring
    rw [h4] at h3
    linarith [(mul_nonneg_iff_of_pos_left (mul_pos hρ hr)).mp h3]
  exact ⟨g, h1, h2⟩

end Best
end OddHulls.B
