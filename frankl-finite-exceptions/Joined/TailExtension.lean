module

public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem rank_mass_denominators {u v w : ℕ} (h : u ≤ v) :
    ((v : ℝ) / w) * ((u : ℝ) / v) = (u : ℝ) / w := by
  by_cases hv : v = 0
  · have hu : u = 0 := by omega
    simp [hu, hv]
  · have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [div_mul_div_comm, mul_comm (w : ℝ) v, mul_div_mul_left _ _ hv']

/-- The strictly positive tail is the sum of the accepted rank masses at
indices above the cutoff. Empty slices contribute zero. -/
theorem upper_eq_sum_rank_mass {a : Parameters} (b : Split a) (D : Family a.n)
    (k : ℕ) :
    b.upper D k = ∑ j ∈ Ioc (k : ℤ) (b.g : ℤ), b.W j * b.p D j := by
  classical
  let A := (slice a.n a.d).filter fun X => X ∈ D
  let R := Ioc (k : ℤ) (b.g : ℤ)
  have hpos (X : Row a.n) (hX : X ∈ slice a.n a.d) :
      b.offset X ≤ (b.g : ℤ) := by
    have hprefix : prefixCount b.m X ≤ a.d := by
      unfold prefixCount
      rw [← mem_slice.mp hX]
      exact card_le_card inter_subset_left
    unfold Split.offset Split.g
    omega
  have hfiber (j : ℤ) : A.filter (fun X => b.offset X = j) = b.rank j ∩ D := by
    ext X
    simp only [A, Split.rank, mem_filter, mem_inter]
    tauto
  have htail : A.filter (fun X => b.offset X ∈ R) =
      (slice a.n a.d).filter (fun X => X ∈ D ∧ (k : ℤ) < b.offset X) := by
    ext X
    simp only [A, R, mem_filter, mem_Ioc]
    constructor
    · exact fun ⟨⟨hs, hd⟩, hlo, _⟩ => ⟨hs, hd, hlo⟩
    · exact fun ⟨hs, hd, hlo⟩ => ⟨⟨hs, hd⟩, hlo, hpos X hs⟩
  have hcard := sum_card_fiberwise_eq_card_filter A R b.offset
  simp_rw [hfiber, htail] at hcard
  unfold Split.upper density
  rw [← hcard, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro j _
  rw [Split.W, Split.p, rank_mass_denominators (card_le_card inter_subset_left)]

/-- Halving each eligible point mass beyond the endpoint halves the full
strict upper tail at each subsequent step. -/
theorem upper_halving_of_rank_halving {a : Parameters} (b : Split a) (D : Family a.n)
    (k : ℕ) (hstep : ∀ j : ℤ, (k : ℤ) < j → j < (b.g : ℤ) →
      b.W (j + 1) * b.p D (j + 1) ≤ (b.W j * b.p D j) / 2) :
    b.upper D (k + 1) ≤ b.upper D k / 2 := by
  classical
  rw [upper_eq_sum_rank_mass, upper_eq_sum_rank_mass]
  let mass (j : ℤ) := b.W j * b.p D j
  let R := Ioc ((k + 1 : ℕ) : ℤ) (b.g : ℤ)
  let Q := Ioc (k : ℤ) (b.g : ℤ)
  have hsub : R.image (fun j => j - 1) ⊆ Q := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have h := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  change (∑ j ∈ R, mass j) ≤ (∑ j ∈ Q, mass j) / 2
  calc
    (∑ j ∈ R, mass j) ≤ ∑ j ∈ R, mass (j - 1) / 2 := by
      apply sum_le_sum
      intro j hj
      have h := mem_Ioc.mp hj
      have h' := hstep (j - 1) (by omega) (by omega)
      simpa [mass] using h'
    _ = ∑ j ∈ R.image (fun j => j - 1), mass j / 2 := by
      symm
      exact sum_image (fun _ _ _ _ h => by omega)
    _ ≤ ∑ j ∈ Q, mass j / 2 := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      unfold mass Split.W Split.p
      positivity
    _ = _ := by rw [sum_div]

/-- The missing mass through a nonpositive cutoff is the sum of its
missing rank masses, indexed by the absolute value of the offset. -/
theorem lowerMissing_eq_sum_rank_mass {a : Parameters} (b : Split a) (D : Family a.n)
    (k : ℕ) :
    b.lowerMissing D k = ∑ l ∈ Icc k b.K, b.W (-(l : ℤ)) * b.reject D l := by
  classical
  let A := (slice a.n a.d).filter fun X => X ∉ D ∧ b.offset X ≤ 0
  let R := Icc k b.K
  let g (X : Row a.n) := (-b.offset X).toNat
  have hfiber (l : ℕ) : A.filter (fun X => g X = l) = b.rank (-(l : ℤ)) \ D := by
    ext X
    simp only [A, Split.rank, g, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨hs, hd, ho⟩, heq⟩
      exact ⟨⟨hs, by omega⟩, hd⟩
    · rintro ⟨⟨hs, ho⟩, hd⟩
      exact ⟨⟨hs, hd, by omega⟩, by omega⟩
  have htail : A.filter (fun X => g X ∈ R) =
      (slice a.n a.d).filter (fun X => X ∉ D ∧ b.offset X ≤ -(k : ℤ)) := by
    ext X
    simp only [A, R, g, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hs, hd, ho⟩, hk, _⟩
      exact ⟨hs, hd, by omega⟩
    · rintro ⟨hs, hd, hk⟩
      refine ⟨⟨hs, hd, by omega⟩, by omega, ?_⟩
      unfold Split.offset
      omega
  have hcard := sum_card_fiberwise_eq_card_filter A R g
  simp_rw [hfiber, htail] at hcard
  unfold Split.lowerMissing density
  rw [← hcard, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro l _
  rw [Split.W, Split.reject, rank_mass_denominators (card_le_card sdiff_subset)]

/-- The positive rank at l is controlled by the mass over (floor(l/2),l]
once the local rank weights and acceptance fractions are bounded below. -/
theorem accepted_rank_from_tail {a : Parameters} (b : Split a) (D : Family a.n)
    (l : ℕ) (hl : l ≤ b.g) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ), w ≤ b.W j)
    (hp : ∀ j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ), b.p D l ≤ b.p D j) :
    ((l - l / 2 : ℕ) : ℝ) * (w * b.p D l) ≤ b.upper D (l / 2) := by
  classical
  let R := Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ)
  have hhalf : l / 2 ≤ l := Nat.div_le_self _ _
  have hcard : R.card = l - l / 2 := by
    unfold R
    rw [Int.card_Ioc]
    omega
  rw [upper_eq_sum_rank_mass, ← hcard, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ j ∈ R, b.W j * b.p D j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul (hW j hj) (hp j hj) (by unfold Split.p; positivity)
        (hw.trans (hW j hj))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have h := mem_Ioc.mp hj
        exact mem_Ioc.mpr ⟨h.1, h.2.trans (by exact_mod_cast hl)⟩
      · intro j _ _
        unfold Split.W Split.p
        positivity

/-- The missing density at offset −l is controlled by the missing mass
over offsets −2l through −l. -/
theorem missing_rank_from_tail {a : Parameters} (b : Split a) (D : Family a.n)
    (l : ℕ) (hl : 2 * l ≤ b.K) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ j ∈ Icc l (2 * l), w ≤ b.W (-(j : ℤ)))
    (hd : ∀ j ∈ Icc l (2 * l), b.reject D l ≤ b.reject D j) :
    ((l + 1 : ℕ) : ℝ) * (w * b.reject D l) ≤ b.lowerMissing D 0 := by
  classical
  let R := Icc l (2 * l)
  have hcard : R.card = l + 1 := by
    unfold R
    rw [Nat.card_Icc]
    omega
  rw [lowerMissing_eq_sum_rank_mass, ← hcard, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ j ∈ R, b.W (-(j : ℤ)) * b.reject D j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul (hW j hj) (hd j hj) (by unfold Split.reject; positivity)
        (hw.trans (hW j hj))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hj).2.trans hl⟩
      · intro j _ _
        unfold Split.W Split.reject
        positivity

/-- A finite bound on the exact ratio past floor(rK/10), from the two
population-size comparisons used at the end of §22.3(4). -/
theorem rank_ratio_far_right {a : Parameters} (b : Split a) (j : ℤ)
    (hr : 100 ≤ a.r) (hj : 0 ≤ j) (hupper : j ≤ (b.g : ℤ))
    (hm : (b.m : ℝ) ≤ 2 * a.r * b.K)
    (hg : (a.r : ℝ) * b.g ≤ 2 * b.N)
    (hfar : (a.r : ℝ) * b.K ≤ 10 * ((j : ℝ) + 1)) :
    rankRatio b j ≤ 1 / 2 := by
  have hr' : (100 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hu' : (j : ℝ) ≤ b.g := by exact_mod_cast hupper
  have hsmall : 50 * (b.g : ℝ) ≤ b.N := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show (0 : ℝ) ≤ b.g by positivity)]
  have hA : 0 < (b.K : ℝ) + j + 1 := by positivity
  have hB : 0 < (b.N : ℝ) - b.g + j + 1 := by
    linarith [show (0 : ℝ) ≤ b.g by positivity]
  have hfirst : (b.m : ℝ) - b.K - j ≤ 20 * ((b.K : ℝ) + j + 1) := by
    linarith [show (0 : ℝ) ≤ b.K by positivity]
  have hsecond : 40 * ((b.g : ℝ) - j) ≤ (b.N : ℝ) - b.g + j + 1 := by
    linarith [show (0 : ℝ) ≤ b.g by positivity]
  unfold rankRatio
  apply (div_le_iff₀ (mul_pos hA hB)).mpr
  calc
    ((b.m : ℝ) - b.K - j) * ((b.g : ℝ) - j)
        ≤ (20 * ((b.K : ℝ) + j + 1)) * ((b.g : ℝ) - j) :=
      mul_le_mul_of_nonneg_right hfirst (sub_nonneg.mpr hu')
    _ = (1 / 2 : ℝ) * ((b.K : ℝ) + j + 1) * (40 * ((b.g : ℝ) - j)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((b.K : ℝ) + j + 1) * ((b.N : ℝ) - b.g + j + 1) :=
      mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = _ := by ring

private theorem pow_mul_linear_correction (t : ℝ) (ht : 0 ≤ t) (p : ℕ) :
    (1 + t)^p * (1 - (p : ℝ) * t) ≤ 1 := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hstep : (1 + t) * (1 - ((p + 1 : ℕ) : ℝ) * t) ≤ 1 - (p : ℝ) * t := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) + 1 by positivity) (sq_nonneg t)]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans ih

/-- Beyond the comparison window of §22.4, a geometric decrease preserves
the polynomial envelope once a single polynomial step costs at most two. -/
theorem polynomial_tail_after_window (upper : ℕ → ℝ) (s amplitude : ℝ)
    (endpoint power : ℕ) (hs : 0 < s) (hamp : 0 ≤ amplitude)
    (hwindow : 2 * (power : ℝ) ≤ s + endpoint)
    (hbase : upper endpoint ≤ amplitude / (1 + (endpoint : ℝ) / s)^power)
    (hstep : ∀ L, endpoint ≤ L → upper (L + 1) ≤ upper L / 2) :
    ∀ L, endpoint ≤ L → upper L ≤ amplitude / (1 + (L : ℝ) / s)^power := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact hbase
  | succ L hL ih =>
    have hz : 0 < s + (L : ℝ) := by positivity
    have hendpoint : (endpoint : ℝ) ≤ L := by exact_mod_cast hL
    have hratio : (power : ℝ) * (1 / (s + L)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hz]
      linarith
    have happly := pow_mul_linear_correction (1 / (s + L)) (by positivity) power
    have hgrowth : (1 + 1 / (s + (L : ℝ)))^power ≤ 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (power : ℝ) * (1 / (s + L)) := by linarith
      have hmul := (mul_le_mul_of_nonneg_left hhalf
        (show 0 ≤ (1 + 1 / (s + (L : ℝ)))^power by positivity)).trans happly
      linarith
    have hrank : 1 + ((L + 1 : ℕ) : ℝ) / s =
        (1 + (L : ℝ) / s) * (1 + 1 / (s + L)) := by
      push_cast
      field_simp
      ring
    have hdenom : (1 + ((L + 1 : ℕ) : ℝ) / s)^power ≤
        2 * (1 + (L : ℝ) / s)^power := by
      rw [hrank, mul_pow, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hgrowth (by positivity)
    calc
      upper (L + 1) ≤ upper L / 2 := hstep L hL
      _ ≤ (amplitude / (1 + (L : ℝ) / s)^power) / 2 :=
        div_le_div_of_nonneg_right ih (by positivity)
      _ = amplitude / (2 * (1 + (L : ℝ) / s)^power) := by rw [div_div, mul_comm]
      _ ≤ amplitude / (1 + ((L + 1 : ℕ) : ℝ) / s)^power :=
        div_le_div_of_nonneg_left hamp (by positivity) hdenom

end WindowRanks
