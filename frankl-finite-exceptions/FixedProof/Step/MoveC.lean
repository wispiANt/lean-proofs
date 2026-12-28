module

public import FixedProof.Step.Move

@[expose] public section

/-! Proposition 36 for bounded `S`, one empty slab: the sets of offset `0` at the new width. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut

set_option maxHeartbeats 1000000 in
/-- Proposition 36 for bounded `S`: if one slab is empty, the family is close to a block at a new width. `B` bounds the slab. -/
theorem small_case (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {a b M : ℕ} {B e δ : ℝ} (hM : 1 ≤ M) (δ0 : 0 < δ)
    (h0 : a = 0 ∨ b = 0) {i l : ℕ} (hai : a = r * i) (hbl : b = r * l) (hm : a ≤ m ∧ m - a + b = t + r * (K - i + l) ∧ ((K - i + l : ℕ) : ℝ) = K - ((a : ℝ) - b) / r)
    (hb : m + b ≤ n) (hab : (a : ℝ) + b ≤ B) (hMH : (M : ℝ) * HH h m ≤ 1) (hBM : 16 * B * HH h m ≤ 1) (hB : 8 * B ≤ δ * (M : ℝ) ^ 2)
    (bad : ∀ j : ℤ, |j| ≤ M → pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F 1 X) ≤ weight n d m K * e)
    (move : ∀ m' K' : ℕ, m' = t + r * K' → |(m' : ℝ) - m| ≤ B → ∃ η', Cut r n t u d m' K' h η' F ∧ 1000000 * r * η' ≤ 1 ∧
      weight n d m K ≤ 48 * Real.exp (2000 * r ^ 2) * weight n d m' K' ∧ HH h m' ≤ 2 * HH h m)
    (he : 3 * M * e * (96 * Real.exp (2000 * r ^ 2)) < δ) :
    ∃ m' K' : ℕ, m' = t + r * K' ∧ |(m' : ℝ) - m| ≤ B ∧ 1 - acc m' d F K' < δ := by
  classical
  have r3 := c.r3; have m0 := c.m0'; have H0 := c.HH0; have W0 := c.W0; have hmn := c.mn; have hh := c.hh
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  rw [← hE] at he move
  obtain ⟨p1, p2, p3⟩ := hm
  obtain ⟨m', hm'⟩ : ∃ m', m' = m - a + b := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = K - i + l := ⟨_, rfl⟩
  rw [← hm', ← hK'] at p2; rw [← hK'] at p3
  have a0 : (0 : ℝ) ≤ a := by positivity
  have b0 : (0 : ℝ) ≤ b := by positivity
  have dm : |(m' : ℝ) - m| ≤ B := by
    have : (m' : ℝ) - m = b - a := by rw [hm']; push_cast [Nat.cast_sub p1]; ring
    rw [this, abs_le]; constructor <;> linarith
  obtain ⟨η', c', hs', w', H'⟩ := move m' K' p2 dm
  refine ⟨m', K', p2, dm, ?_⟩
  by_contra hno
  push Not at hno
  have H0' := c'.HH0; have m0' := c'.m0'
  obtain ⟨g1, _, _⟩ := c.rank_down hs hMH
  have B0 : 0 ≤ B := by linarith
  have cmp := c'.compare hs' (m₀ := m) (K₀ := K) (a := a) (b := b) (M := M) h0 p1 hm' hb p3 (fun X => X ∉ F) {0}
    (z := 0) (D := M) (lam := δ) (β := weight n d m K * e) (fun y hy => ?_) (by simp) (by positivity) (by simp) ?_ ?_ (fun y hy => ?_) fun j hj => ?_
  · rw [sum_singleton, add_zero] at cmp
    have e0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((pr_nonneg _).trans (bad 0 (by rw [abs_zero]; positivity))) W0
    have h1 : (2 * (M : ℝ) + 1) * (weight n d m K * e) ≤ 3 * M * (weight n d m K * e) := by gcongr; linarith
    have h2 : δ / 2 * weight n d m K ≤ 48 * E * (3 * M * (weight n d m K * e)) := by
      calc _ ≤ δ / 2 * (48 * E * weight n d m' K') := by gcongr
        _ = 48 * E * (δ / 2 * weight n d m' K') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cmp.trans h1) (by positivity)
    have h3 : weight n d m K * δ ≤ weight n d m K * (3 * M * e * (96 * E)) := by linarith
    have := le_of_mul_le_mul_left h3 W0
    linarith
  · rw [mem_singleton.mp hy]; simp
  · have := c'.h_le_HH
    calc _ ≤ B * (2 * (2 * HH h m) + 2 * 0 / m') := by gcongr; linarith
      _ = 16 * B * HH h m / 4 := by ring
      _ ≤ 1 / 4 := by gcongr
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [mem_singleton.mp hy, add_zero]
    have hdm := c'.hdm; have hKd := c'.hKd
    rw [pr_rank_not_mem c'.mn c'.K_le_m hKd (by omega), mul_comm]
    exact mul_le_mul_of_nonneg_left hno (weight_nonneg _ _ _ _)
  · refine (pr_mono fun X _ hX => ?_).trans (bad j hj)
    obtain ⟨h1, ⟨y, hy, h2⟩, h3⟩ := hX
    refine ⟨h1, .inr ⟨h3, ?_⟩⟩
    have e1 := inside_shift (m := m) h0 p1 X
    rw [← hm', h2, mem_singleton.mp hy, add_zero, p3] at e1
    linarith

end Cut
end Last
