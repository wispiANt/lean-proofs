module

public import FixedProof.Last.Proj
public import FixedProof.Scale

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The normalized direction obtained from the two side means in Lemma 61. -/
noncomputable def normalizedScore {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (x : Fin n) : ℝ :=
  let μ := lin a (inside n m) / (m : ℝ)
  let ν := lin a (inside n m)ᶜ / (n - m : ℕ)
  (a x - if x.val < m then μ else ν) / (ν - μ)

/-- The side means centre the normalized direction. Its monotonicity and
cross bound follow from monotonicity of the original direction and the
positivity of the normalizer. -/
theorem normalized_score_geometry {n m : ℕ} {a : Fin n → ℝ} (hm : 0 < m)
    (hn : m < n) (mono : Monotone a)
    (pos : 0 < lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)) :
    let c := normalizedScore m a
    Centred m c ∧ MonoSides m c ∧
      (∀ x y : Fin n, x.val < m → m ≤ y.val → c x - c y ≤ 1) ∧
      ∀ x : Fin n, (if x.val < m then c x else -c x) ≤ 1 := by
  classical
  let I := inside n m
  let μ := lin a I / (m : ℝ)
  let ν := lin a Iᶜ / (n - m : ℕ)
  let Δ := ν - μ
  let c := normalizedScore m a
  have hf {x : Fin n} (hx : x ∈ I) : c x = (a x - μ) / Δ := by
    have h : x.val < m := (mem_filter.mp hx).2
    simp only [c, normalizedScore, ite_eq_left h, I, μ, Δ, ν]
  have hg {x : Fin n} (hx : x ∈ Iᶜ) : c x = (a x - ν) / Δ := by
    have h : ¬ x.val < m := fun hh => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, hh⟩)
    simp only [c, normalizedScore, ite_eq_right h, I, ν, Δ, μ]
  have iCard : I.card = m := card_inside hn.le
  have oCard : Iᶜ.card = n - m := by rw [card_compl, Fintype.card_fin, iCard]
  have i0 : (m : ℝ) ≠ 0 := by positivity
  have o0 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - m ≠ 0 by omega)
  have centred : Centred m c := by
    constructor
    · change ∑ x ∈ I, c x = 0
      calc
        _ = ((∑ x ∈ I, a x) - I.card * μ) / Δ := by
          simp only [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul,
            sum_congr rfl (fun x hx => hf hx)]
        _ = 0 := by
          rw [iCard]
          dsimp only [μ, lin]
          rw [mul_div_cancel₀ _ i0, sub_self, zero_div]
    · change ∑ x ∈ Iᶜ, c x = 0
      calc
        _ = ((∑ x ∈ Iᶜ, a x) - Iᶜ.card * ν) / Δ := by
          simp only [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul,
            sum_congr rfl (fun x hx => hg hx)]
        _ = 0 := by
          rw [oCard]
          dsimp only [ν, lin]
          rw [mul_div_cancel₀ _ o0, sub_self, zero_div]
  have cross : ∀ x y : Fin n, x.val < m → m ≤ y.val → c x - c y ≤ 1 := by
    intro x y hx hy
    rw [hf (mem_filter.mpr ⟨mem_univ _, hx⟩), hg (mem_compl.mpr
      (fun h => (not_lt_of_ge hy) (mem_filter.mp h).2))]
    rw [← sub_div, div_le_one pos]
    change a x - μ - (a y - ν) ≤ ν - μ
    linarith only [mono (Fin.le_def.mpr (hx.le.trans hy))]
  refine ⟨centred, ?_, cross, ?_⟩
  · intro x y hxy hxy'
    change c x ≤ c y
    by_cases hx : x.val < m
    · rw [hf (mem_filter.mpr ⟨mem_univ _, hx⟩),
        hf (mem_filter.mpr ⟨mem_univ _, hxy'.mp hx⟩)]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (mono hxy) μ) pos.le
    · have hy := fun h => hx (hxy'.mpr h)
      rw [hg (mem_compl.mpr fun h => hx (mem_filter.mp h).2),
        hg (mem_compl.mpr fun h => hy (mem_filter.mp h).2)]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (mono hxy) ν) pos.le
  · intro x
    by_cases hx : x.val < m
    · rw [ite_eq_left hx]
      have s : ∑ y ∈ Iᶜ, (c x - 1) ≤ ∑ y ∈ Iᶜ, c y := by
        apply sum_le_sum
        intro y hy
        have hy' : m ≤ y.val := not_lt.mp fun hh => (mem_compl.mp hy)
          (mem_filter.mpr ⟨mem_univ _, hh⟩)
        linarith only [cross x y hx hy']
      rw [sum_const, nsmul_eq_mul, oCard] at s
      have always := centred.2
      change ∑ y ∈ Iᶜ, c y = 0 at always
      rw [always] at s
      have oPos : (0 : ℝ) < (n - m : ℕ) := lt_of_le_of_ne (Nat.cast_nonneg _) o0.symm
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right s oPos)
    · rw [ite_eq_right hx]
      have s : ∑ y ∈ I, c y ≤ ∑ y ∈ I, (1 + c x) := by
        apply sum_le_sum
        intro y hy
        linarith only [cross y x (mem_filter.mp hy).2 (not_lt.mp hx)]
      rw [sum_const, nsmul_eq_mul, iCard] at s
      have always := centred.1
      change ∑ y ∈ I, c y = 0 at always
      rw [always] at s
      have iPos : (0 : ℝ) < m := by positivity
      have := nonneg_of_mul_nonneg_right s iPos
      linarith

/-- The location correlation, at a width whose outside is at least half
as large as its inside, gives the positive normalizer on the square-root
scale. -/
theorem scale_of_location_contrast {n m : ℕ} {a : Fin n → ℝ} (hm : 0 < m)
    (hn : m < n) (room : m ≤ 2 * (n - m)) (total : ∑ x, a x = 0)
    (near : |-(lin a (inside n m)) / √((m : ℝ) * (1 - m / n)) - 1| ≤ 1 / 2) :
    let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - lin a (inside n m) / (m : ℝ)
    1 / 2 ≤ Δ * √(m : ℝ) ∧ Δ * √(m : ℝ) ≤ 4 := by
  let M : ℝ := m
  let N : ℝ := (n - m : ℕ)
  let A := lin a (inside n m)
  let Δ := lin a (inside n m)ᶜ / (n - m : ℕ) - A / M
  have M0 : 0 < M := by unfold M; positivity
  have N0 : 0 < N := by unfold N; exact_mod_cast (show 0 < n - m by omega)
  have R : M ≤ 2 * N := by unfold M N; exact_mod_cast room
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have sidesum := split_sides (m := m) a
  rw [total] at sidesum
  change 0 = A + lin a (inside n m)ᶜ at sidesum
  have out : lin a (inside n m)ᶜ = -A := by linarith
  have norm_eq : (m : ℝ) * (1 - m / n) = M * N / (M + N) := by
    dsimp [M, N]
    rw [Nat.cast_sub hn.le, show (m : ℝ) + ((n : ℝ) - m) = n by ring]
    field_simp
  change |-(A) / √((m : ℝ) * (1 - m / n)) - 1| ≤ 1 / 2 at near
  rw [norm_eq] at near
  have eq : Δ * √(M * N / (M + N)) = -A / √(M * N / (M + N)) := by
    unfold Δ
    rw [out]
    exact Curved.normalizer M0 N0
  rw [← eq] at near
  have h := abs_le.mp near
  exact Curved.normalizer_bounds M0 R (by linarith only [h.1]) (by linarith only [h.2])

/-- The max-coordinate estimate transfers to the normalized score once
the side-mean difference is bounded below. -/
theorem normalized_score_bound {n m : ℕ} {a : Fin n → ℝ} (hm : 0 < m) (hn : m < n)
    {C : ℝ} (ha : ∀ x, |a x| ≤ C / √(m : ℝ))
    (scale : 1 / 2 ≤ (lin a (inside n m)ᶜ / (n - m : ℕ) -
      lin a (inside n m) / (m : ℝ)) * √(m : ℝ)) :
    ∀ x, |normalizedScore m a x| ≤ 4 * C := by
  let I := inside n m
  let P := √(m : ℝ)
  have P0 : 0 < P := by unfold P; positivity
  have avg_abs (s : Finset (Fin n)) (hs : 0 < s.card) :
      |lin a s / (s.card : ℝ)| ≤ C / P := by
    have c0 : (0 : ℝ) < s.card := by exact_mod_cast hs
    rw [abs_div, abs_of_pos c0, div_le_iff₀ c0]
    unfold lin
    calc
      |∑ x ∈ s, a x| ≤ ∑ x ∈ s, |a x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ s, C / P := sum_le_sum fun x _ => ha x
      _ = C / P * s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have inside_card : I.card = m := card_inside hn.le
  have outside_card : Iᶜ.card = n - m := card_outside hn.le
  have hI := avg_abs I (by rwa [inside_card])
  have hO := avg_abs Iᶜ (by rw [outside_card]; omega)
  rw [inside_card] at hI
  rw [outside_card] at hO
  intro x
  unfold normalizedScore
  dsimp only
  change |Curved.score (a x) (if x.val < m then lin a I / (m : ℝ)
    else lin a Iᶜ / (n - m : ℕ))
    (lin a Iᶜ / (n - m : ℕ) - lin a I / (m : ℝ))| ≤ _
  apply Curved.score_bound P0 scale (ha x) _ le_rfl
  split_ifs <;> assumption

end Last
