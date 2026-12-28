module

public import FixedProof.Exchange.Matching

@[expose] public section

/-! A score displacement under a matching is a sum over its active pairs. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {M : ℕ}

noncomputable def crossingScore (c : Fin M → ℝ) (X : Finset (Fin M)) (x y : Fin M) : ℝ :=
  if x ∈ X then (if y ∈ X then 0 else c y - c x)
  else (if y ∈ X then c x - c y else 0)

theorem one_swap_score (c : Fin M → ℝ) (X : Finset (Fin M)) (x y : Fin M) :
    subScore c (X.image (Equiv.swap x y)) - subScore c X = crossingScore c X x y := by
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · rw [swap_image_same X (iff_of_true hx hy), sub_self]
    simp [crossingScore, hx, hy]
  · rw [swap_image_cross X hx hy]
    have h : y ∉ X.erase x := fun hm => hy (mem_erase.1 hm).2
    simp only [crossingScore, if_pos hx, if_neg hy, subScore, sum_insert h]
    rw [← sum_erase_add X c hx]
    ring
  · rw [Equiv.swap_comm, swap_image_cross X hy hx]
    have h : x ∉ X.erase y := fun hm => hx (mem_erase.1 hm).2
    simp only [crossingScore, if_neg hx, if_pos hy, subScore, sum_insert h]
    rw [← sum_erase_add X c hy]
    ring
  · rw [swap_image_same X (iff_of_false hx hy), sub_self]
    simp [crossingScore, hx, hy]

private theorem mem_image_fixed {x : Fin M} {σ : Equiv.Perm (Fin M)} (h : σ x = x)
    (X : Finset (Fin M)) : x ∈ X.image σ ↔ x ∈ X := by
  constructor
  · rintro hx
    obtain ⟨y, hy, e⟩ := mem_image.1 hx
    exact σ.injective (e.trans h.symm) ▸ hy
  · intro hx
    exact mem_image.2 ⟨x, hx, h⟩

theorem swaps_score {I : Type*} [DecidableEq I] {i j : I → Fin M} (h : Dis i j)
    (A : Finset I) (c : Fin M → ℝ) (X : Finset (Fin M)) :
    subScore c (X.image (swp i j A)) - subScore c X =
      ∑ s ∈ A, crossingScore c X (i s) (j s) := by
  induction A using Finset.induction_on with
  | empty => simp [swp_empty]
  | insert s A hs ih =>
    rw [swp_insert h hs, image_perm_mul, sum_insert hs]
    have first := one_swap_score c (X.image (swp i j A)) (i s) (j s)
    have l : swp i j A (i s) = i s := by rw [swp_i h, if_neg hs]
    have r : swp i j A (j s) = j s := by rw [swp_j h, if_neg hs]
    simp only [crossingScore, mem_image_fixed l, mem_image_fixed r] at first
    simp only [crossingScore] at ih ⊢
    linarith

theorem crossingScore_sum_sq {I : Type*} [Fintype I] {i j : I → Fin M} (h : Dis i j)
    (c : Fin M → ℝ) (X : Finset (Fin M)) :
    (∑ s, crossingScore c X (i s) (j s) ^ 2) ≤ 4 * ∑ x, c x ^ 2 := by
  classical
  have bound (f : I → Fin M) (hf : Function.Injective f) :
      ∑ s, c (f s)^2 ≤ ∑ x, c x^2 := by
    rw [← sum_image (s := univ) (g := f) (f := fun x => c x^2) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have pt (s : I) : crossingScore c X (i s) (j s)^2 ≤ 2 * (c (i s))^2 + 2 * (c (j s))^2 := by
    unfold crossingScore
    split_ifs <;> nlinarith [sq_nonneg (c (i s) + c (j s)), sq_nonneg (c (i s)), sq_nonneg (c (j s))]
  exact (sum_le_sum fun s _ => pt s).trans (by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [bound i h.ii, bound j h.jj])

theorem matching_cosine_point {σ : Equiv.Perm (Fin M)} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (c : Fin M → ℝ) (X : Finset (Fin M)) :
    let q := ∑ x, c x^2
    let Z := fun A => subScore c (X.image (matching M σ A)) - subScore c X
    let R := ∑ s : Fin (M / 2), dz (crossingScore c X (σ (matchLo M s)) (σ (matchHi M s)))
    4 * p / (1 + 16 * p * q) * R ≤
      ∑ A : Finset (Fin (M / 2)), wt p A * (1 - Real.cos (2 * Real.pi * Z A)) := by
  intro q Z R
  have h := relabel_dis (match_dis M) σ
  have e := swaps_cos hp hp' (fun s => crossingScore c X (σ (matchLo M s)) (σ (matchHi M s)))
  have ez (A : Finset (Fin (M / 2))) :
      (∑ s ∈ A, crossingScore c X (σ (matchLo M s)) (σ (matchHi M s))) = Z A :=
    (swaps_score h A c X).symm
  simp only [ez] at e
  change (∑ A, wt p A * Real.cos (2 * Real.pi * Z A)) ≤ Real.exp (-(4 * p * R)) at e
  let u := 4 * p * R
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => dz_nonneg _
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have Rq : R ≤ 4 * q :=
    (sum_le_sum fun _ _ => dz_le_sq _).trans (crossingScore_sum_sq h c X)
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have u1 : u ≤ 16 * p * q := by
    exact (mul_le_mul_of_nonneg_left Rq (by positivity : 0 ≤ 4 * p)).trans_eq (by ring)
  have ee : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
  have ef : 1 / (1 + u) = 1 - u / (1 + u) := by field_simp; ring
  have eu : u / (1 + 16 * p * q) ≤ u / (1 + u) := by gcongr
  simp only [mul_sub, mul_one, sum_sub_distrib, wt_sum]
  rw [ef] at ee
  rw [show 4 * p / (1 + 16 * p * q) * R = u / (1 + 16 * p * q) by dsimp [u]; ring]
  linarith

end Exchange
