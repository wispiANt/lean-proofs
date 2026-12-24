module

public import Chains.Levers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Inside a hop two letters of equal parity can be exchanged without changing the polygon. So
The protrusion bound covers every letter of the hop, not only the first and the last one. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

/-- Lift an angle to within `π` of a given one. -/
theorem lift_angle (β c : ℝ) : ∃ β', unit β' = unit β ∧ |β' - c| ≤ π := by
  have hr := abs_sub_round ((β - c) / (2 * π))
  have hpi := pi_pos
  refine ⟨β - round ((β - c) / (2 * π)) * (2 * π), ?_, ?_⟩
  · simp only [unit, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  · rw [show β - round ((β - c) / (2 * π)) * (2 * π) - c =
      ((β - c) / (2 * π) - round ((β - c) / (2 * π))) * (2 * π) by field_simp; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith

/-- Some vertex of either type is high in a given direction. -/
theorem near_vertex {k : ℕ} (hk : 5 ≤ k) (p : ℤ) (β : ℝ) :
    ∃ j : ℤ, (j - p) % 2 = 0 ∧ cos (ang k) ≤ sin (β - j * ang k) := by
  obtain ⟨j, hj, h⟩ := near_letter (ang_facts hk).1 p (β - π/2)
  refine ⟨j, hj, (cos_near hk h).trans (le_of_eq ?_)⟩
  rw [show j * ang k - (β - π/2) = π/2 - (β - j * ang k) by ring, cos_pi_div_two_sub]

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

theorem Best.hop_ne (B : Best k m h L) {u v : Label} (hE : Edge L u v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ β, pos k h v - pos k h u = ρ • unit β := by
  obtain ⟨a, ha, rfl, rfl⟩ := edge_index.mp hE
  have h3 := B.mem.three
  obtain ⟨ρ, hρ, β, _, _, e⟩ := polar (F := pos k h (nth L (a+1)) - pos k h (nth L a)) (by
    intro h0
    have h0 := sub_eq_zero.mp h0
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · have := B.index_pos (show 0 < 0 + 1 by omega) (show 0 + 1 < 2 by omega) (by omega)
      rw [h0, turn_left] at this; exact lt_irrefl _ this
    · have := B.index_pos hp (show a < a + 1 by omega) (by omega)
      rw [h0, turn_right] at this; exact lt_irrefl _ this)
  exact ⟨ρ, hρ, β, e⟩

/-- Height of the centres above the hop line of direction `β`. -/
def height (k : ℕ) (h : ℕ → ℤ) (β : ℝ) (v : ℕ) : ℝ := det (centre k h v) (unit β)

theorem height_succ (k : ℕ) (h : ℕ → ℤ) (β : ℝ) (v : ℕ) :
    height k h β (v+1) = height k h β v + sin (β - h v * ang k) := by
  simp only [height, centre_succ, det, unit, Prod.fst_add, Prod.snd_add, sin_sub]; ring

/-- The protrusion bound at a hop of direction `β`. -/
theorem Best.frame (B : Best k m h L) {u v : Label} (hE : Edge L u v) {ρ β : ℝ} (hρ : 0 < ρ)
    (e : pos k h v - pos k h u = ρ • unit β) :
    (∀ (w : ℕ) (j : ℤ), Corner (w, j) → u.1 ≤ w → w ≤ v.1 →
      height k h β w + rad k * sin (β - j * ang k) ≤ height k h β u.1 + rad k * sin (β - u.2 * ang k)) ∧
    height k h β v.1 + rad k * sin (β - v.2 * ang k) = height k h β u.1 + rad k * sin (β - u.2 * ang k) := by
  have hp : ∀ z : Label, height k h β z.1 + rad k * sin (β - z.2 * ang k) = det (pos k h z) (unit β) := by
    intro z
    simp only [height, pos, det, unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, sin_sub]; ring
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at e1 e2
  constructor
  · intro w j hj h1 h2
    have := B.edge hE hj h1 h2
    rw [hp (w, j), hp u]
    simp only [turn, det, Prod.fst_sub, Prod.snd_sub, e1, e2, unit] at this ⊢
    have := (mul_nonneg_iff_of_pos_left hρ).mp (by linarith :
      0 ≤ ρ * (cos β * ((pos k h (w, j)).2 - (pos k h u).2) - sin β * ((pos k h (w, j)).1 - (pos k h u).1)))
    linarith
  · rw [hp, hp]
    simp only [det, unit]
    linear_combination sin β * e1 - cos β * e2

theorem Best.outside (B : Best k m h L) {u v : Label} (hE : Edge L u v) :
    ∀ a ∈ L, a.1 ≤ u.1 ∨ v.1 ≤ a.1 := by
  obtain ⟨A, C, rfl⟩ := hE
  have hm := B.mem.mono
  simp only [append_assoc, cons_append, nil_append, pairwise_append, pairwise_cons, mem_cons,
    mem_append] at hm ⊢
  rintro a (h | rfl | rfl | h)
  · exact Or.inl (hm.2.2 a h u (Or.inl rfl))
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  · exact Or.inr (hm.2.1.2.1 a h)

theorem Edge.mem {u v : Label} (hE : Edge L u v) : u ∈ L ∧ v ∈ L :=
  ⟨hE.subset (by simp), hE.subset (by simp)⟩

/-- Exchange two letters of a hop. -/
theorem Best.swap (B : Best k m h L) {u v : Label} (hE : Edge L u v) {i j : ℕ}
    (hi : u.1 ≤ i) (hi' : i < v.1) (hj : u.1 ≤ j) (hj' : j < v.1) (hij : ((i:ℤ) - j) % 2 = 0) :
    Best k m (h ∘ Equiv.swap i j) L ∧ ∀ a ∈ L, pos k (h ∘ Equiv.swap i j) a = pos k h a := by
  have hv := (B.mem.corner v hE.mem.2).1
  have hp : ∀ a ∈ L, pos k (h ∘ Equiv.swap i j) a = pos k h a := by
    intro a ha
    have : centre k (h ∘ Equiv.swap i j) a.1 = centre k h a.1 := by
      rcases B.outside hE a ha with h1 | h1
      · refine Finset.sum_congr rfl fun l hl => ?_
        have := Finset.mem_range.mp hl
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · refine Equiv.Perm.sum_comp (Equiv.swap i j) (Finset.range a.1) (fun l => unit (h l * ang k)) ?_
        intro l hl
        have : l = i ∨ l = j := by
          by_contra! hne
          exact hl (Equiv.swap_apply_of_ne_of_ne hne.1 hne.2)
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
    simp only [pos, this]
  refine ⟨B.translate ?_ 0 (by simpa using hp), hp⟩
  intro l hl
  have h1 := B.mem.word l hl
  have h2 := B.mem.word i (by omega)
  have h3 := B.mem.word j (by omega)
  rw [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with e1 e2
  · subst e1; omega
  · subst e2; omega
  · exact h1

/-- Exchange a letter into the first and another into the second place. -/
theorem Best.swap2 (B : Best k m h L) {u v : Label} (hE : Edge L u v) {x y i j : ℕ}
    (hx : u.1 ≤ x ∧ x < v.1) (hy : u.1 ≤ y ∧ y < v.1) (hi : u.1 ≤ i ∧ i < v.1) (hj : u.1 ≤ j ∧ j < v.1)
    (hxy : ((x:ℤ) - y) % 2 = 1) (hxi : ((x:ℤ) - i) % 2 = 0) (hyj : ((y:ℤ) - j) % 2 = 0) :
    ∃ g, Best k m g L ∧ (∀ a ∈ L, pos k g a = pos k h a) ∧ g x = h i ∧ g y = h j := by
  obtain ⟨B1, p1⟩ := B.swap hE hx.1 hx.2 hi.1 hi.2 hxi
  obtain ⟨B2, p2⟩ := B1.swap hE hy.1 hy.2 hj.1 hj.2 hyj
  refine ⟨_, B2, fun a ha => (p2 a ha).trans (p1 a ha), ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (a := y) (b := j) (x := x) (by omega) (by omega),
      Equiv.swap_apply_left]
  · simp only [Function.comp_apply]
    rw [Equiv.swap_apply_left y j,
      Equiv.swap_apply_of_ne_of_ne (a := x) (b := i) (x := j) (by omega) (by omega)]

end Best
end Chains
