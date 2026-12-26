module

public import FourPSD.Statement

@[expose] public section

noncomputable section
namespace Four

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The weighted sum of repeated words and their reflections. -/
def F (A B C D : E →L[𝕜] E) : ℝ :=
    1 * (‖A * A * A * A‖ + ‖D * D * D * D‖) +
    1 * (‖B * B * B * B‖ + ‖C * C * C * C‖) +
    12 * (‖A * A * A * B‖ + ‖D * D * D * C‖) +
    12 * (‖A * A * B * A‖ + ‖D * D * C * D‖) +
    6 * (‖A * A * B * B‖ + ‖D * D * C * C‖) +
    6 * (‖A * B * B * A‖ + ‖D * C * C * D‖) +
    6 * (‖A * B * A * B‖ + ‖D * C * D * C‖) +
    16 * (‖A * A * B * C‖ + ‖D * D * C * B‖) +
    8 * (‖A * A * B * D‖ + ‖D * D * C * A‖) +
    8 * (‖A * B * B * C‖ + ‖D * C * C * B‖) +
    4 * (‖A * B * B * D‖ + ‖D * C * C * A‖) +
    24 * (‖B * A * B * C‖ + ‖C * D * C * B‖) +
    12 * (‖A * B * C * A‖ + ‖D * C * B * D‖)

private abbrev WordFn := Label → Label → Label → Label → ℝ

private def weighted (g : WordFn) : ℝ :=
    1 * (g 0 0 0 0 + g 3 3 3 3) +
    1 * (g 1 1 1 1 + g 2 2 2 2) +
    12 * (g 0 0 0 1 + g 3 3 3 2) +
    12 * (g 0 0 1 0 + g 3 3 2 3) +
    6 * (g 0 0 1 1 + g 3 3 2 2) +
    6 * (g 0 1 1 0 + g 3 2 2 3) +
    6 * (g 0 1 0 1 + g 3 2 3 2) +
    16 * (g 0 0 1 2 + g 3 3 2 1) +
    8 * (g 0 0 1 3 + g 3 3 2 0) +
    8 * (g 0 1 1 2 + g 3 2 2 1) +
    4 * (g 0 1 1 3 + g 3 2 2 0) +
    24 * (g 1 0 1 2 + g 2 3 2 1) +
    12 * (g 0 1 2 0 + g 3 2 1 3)

private def tails (g : WordFn) (i j : Label) := ∑ k, ∑ l, g i j k l

/-- The first two letters are either equal (4 choices) or different (12 choices). -/
private theorem split_tails (g : WordFn)
    (hs : ∀ (τ : Equiv.Perm Label) i j k l, g (τ i) (τ j) (τ k) (τ l) = g i j k l) :
    ∑ i, ∑ j, tails g i j = 4 * tails g 0 0 + 12 * tails g 0 1 := by
  have ht (τ : Equiv.Perm Label) (i j : Label) : tails g (τ i) (τ j) = tails g i j := by
    unfold tails
    rw [← Equiv.sum_comp τ (fun k => ∑ l, g (τ i) (τ j) k l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp τ (fun l => g (τ i) (τ j) (τ k) l)]
    exact Finset.sum_congr rfl fun l _ => hs τ i j k l
  have t02 : tails g 0 2 = tails g 0 1 := ht (Equiv.swap 1 2) 0 1
  have t03 : tails g 0 3 = tails g 0 1 := ht (Equiv.swap 1 3) 0 1
  have t10 : tails g 1 0 = tails g 0 1 := ht (Equiv.swap 0 1) 0 1
  have t11 : tails g 1 1 = tails g 0 0 := ht (Equiv.swap 0 1) 0 0
  have t12 : tails g 1 2 = tails g 0 1 := ht ((Equiv.swap 0 1).trans (Equiv.swap 0 2)) 0 1
  have t13 : tails g 1 3 = tails g 0 1 := ht ((Equiv.swap 0 1).trans (Equiv.swap 0 3)) 0 1
  have t20 : tails g 2 0 = tails g 0 1 := ht ((Equiv.swap 0 2).trans (Equiv.swap 1 0)) 0 1
  have t21 : tails g 2 1 = tails g 0 1 := ht (Equiv.swap 0 2) 0 1
  have t22 : tails g 2 2 = tails g 0 0 := ht (Equiv.swap 0 2) 0 0
  have t23 : tails g 2 3 = tails g 0 1 := ht ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 0 1
  have t30 : tails g 3 0 = tails g 0 1 := ht ((Equiv.swap 0 3).trans (Equiv.swap 1 0)) 0 1
  have t31 : tails g 3 1 = tails g 0 1 := ht (Equiv.swap 0 3) 0 1
  have t32 : tails g 3 2 = tails g 0 1 := ht ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 1
  have t33 : tails g 3 3 = tails g 0 0 := ht (Equiv.swap 0 3) 0 0
  simp only [Fin.sum_univ_four, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33]
  ring

/-- Average over the symmetric group first, then count the remaining word patterns. -/
private theorem pattern_sum (g : WordFn)
    (hs : ∀ (τ : Equiv.Perm Label) i j k l, g (τ i) (τ j) (τ k) (τ l) = g i j k l)
    (hr : ∀ i j k l, g i j k l = g l k j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, g i j k l) = weighted g + 24 * g 0 1 2 3 := by
  have e0002 : g 0 0 0 2 = g 0 0 0 1 := hs (Equiv.swap 1 2) 0 0 0 1
  have e0003 : g 0 0 0 3 = g 0 0 0 1 := hs (Equiv.swap 1 3) 0 0 0 1
  have e0013 : g 0 0 1 3 = g 0 0 1 2 := hs (Equiv.swap 2 3) 0 0 1 2
  have e0020 : g 0 0 2 0 = g 0 0 1 0 := hs (Equiv.swap 1 2) 0 0 1 0
  have e0021 : g 0 0 2 1 = g 0 0 1 2 := hs (Equiv.swap 1 2) 0 0 1 2
  have e0022 : g 0 0 2 2 = g 0 0 1 1 := hs (Equiv.swap 1 2) 0 0 1 1
  have e0023 : g 0 0 2 3 = g 0 0 1 2 := hs ((Equiv.swap 1 2).trans (Equiv.swap 1 3)) 0 0 1 2
  have e0030 : g 0 0 3 0 = g 0 0 1 0 := hs (Equiv.swap 1 3) 0 0 1 0
  have e0031 : g 0 0 3 1 = g 0 0 1 2 := hs ((Equiv.swap 1 3).trans (Equiv.swap 2 1)) 0 0 1 2
  have e0032 : g 0 0 3 2 = g 0 0 1 2 := hs (Equiv.swap 1 3) 0 0 1 2
  have e0033 : g 0 0 3 3 = g 0 0 1 1 := hs (Equiv.swap 1 3) 0 0 1 1
  have e0100 : g 0 1 0 0 = g 0 0 1 0 := (hr 0 1 0 0).trans (rfl)
  have e0102 : g 0 1 0 2 = g 1 0 1 2 := hs (Equiv.swap 1 0) 1 0 1 2
  have e0103 : g 0 1 0 3 = g 1 0 1 2 := hs ((Equiv.swap 1 0).trans (Equiv.swap 2 3)) 1 0 1 2
  have e0111 : g 0 1 1 1 = g 0 0 0 1 := (hr 0 1 1 1).trans (hs (Equiv.swap 0 1) 0 0 0 1)
  have e0113 : g 0 1 1 3 = g 0 1 1 2 := hs (Equiv.swap 2 3) 0 1 1 2
  have e0121 : g 0 1 2 1 = g 1 0 1 2 := (hr 0 1 2 1).trans (hs (Equiv.swap 0 2) 1 0 1 2)
  have e0122 : g 0 1 2 2 = g 0 0 1 2 := (hr 0 1 2 2).trans (hs (Equiv.swap 0 2) 0 0 1 2)
  have e0130 : g 0 1 3 0 = g 0 1 2 0 := hs (Equiv.swap 2 3) 0 1 2 0
  have e0131 : g 0 1 3 1 = g 1 0 1 2 := (hr 0 1 3 1).trans (hs ((Equiv.swap 0 3).trans (Equiv.swap 2 0)) 1 0 1 2)
  have e0132 : g 0 1 3 2 = g 0 1 2 3 := hs (Equiv.swap 2 3) 0 1 2 3
  have e0133 : g 0 1 3 3 = g 0 0 1 2 := (hr 0 1 3 3).trans (hs ((Equiv.swap 0 3).trans (Equiv.swap 2 0)) 0 0 1 2)
  have e3333 : g 3 3 3 3 = g 0 0 0 0 := hs (Equiv.swap 0 3) 0 0 0 0
  have e1111 : g 1 1 1 1 = g 0 0 0 0 := hs (Equiv.swap 0 1) 0 0 0 0
  have e2222 : g 2 2 2 2 = g 0 0 0 0 := hs (Equiv.swap 0 2) 0 0 0 0
  have e3332 : g 3 3 3 2 = g 0 0 0 1 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 0 0 1
  have e3323 : g 3 3 2 3 = g 0 0 1 0 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 0 1 0
  have e3322 : g 3 3 2 2 = g 0 0 1 1 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 0 1 1
  have e3223 : g 3 2 2 3 = g 0 1 1 0 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 1 1 0
  have e3232 : g 3 2 3 2 = g 0 1 0 1 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 1 0 1
  have e3321 : g 3 3 2 1 = g 0 0 1 2 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 0 1 2
  have e3320 : g 3 3 2 0 = g 0 0 1 2 := hs (((Equiv.swap 0 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 0)) 0 0 1 2
  have e3221 : g 3 2 2 1 = g 0 1 1 2 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 1 1 2
  have e3220 : g 3 2 2 0 = g 0 1 1 2 := hs (((Equiv.swap 0 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 0)) 0 1 1 2
  have e2321 : g 2 3 2 1 = g 1 0 1 2 := hs ((Equiv.swap 1 2).trans (Equiv.swap 0 3)) 1 0 1 2
  have e3213 : g 3 2 1 3 = g 0 1 2 0 := hs ((Equiv.swap 0 3).trans (Equiv.swap 1 2)) 0 1 2 0
  change (∑ i, ∑ j, tails g i j) = _
  rw [split_tails g hs]
  simp only [tails, weighted, Fin.sum_univ_four,
    e0002, e0003, e0013, e0020, e0021, e0022, e0023, e0030, e0031, e0032,
    e0033, e0100, e0102, e0103, e0111, e0113, e0121, e0122, e0130, e0131,
    e0132, e0133, e3333, e1111, e2222, e3332, e3323, e3322, e3223, e3232,
    e3321, e3320, e3221, e3220, e2321, e3213]
  ring

private def orbitSum (f : WordFn) (i j k l : Label) :=
  ∑ σ : Equiv.Perm Label, f (σ i) (σ j) (σ k) (σ l)

private theorem orbit_total (f : WordFn) :
    (∑ i, ∑ j, ∑ k, ∑ l, orbitSum f i j k l) =
    24 * (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) := by
  have hcomm (b : Label → Equiv.Perm Label → ℝ) :
      (∑ i, ∑ σ, b i σ) = ∑ σ, ∑ i, b i σ := Finset.sum_comm
  have htotal (σ : Equiv.Perm Label) :
      (∑ i, ∑ j, ∑ k, ∑ l, f (σ i) (σ j) (σ k) (σ l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    exact Fintype.sum_equiv σ _ _ fun l => rfl
  unfold orbitSum
  simp_rw [hcomm, htotal]
  norm_num [Fintype.card_perm, Label, Nat.factorial, nsmul_eq_mul]

private theorem orbit_patterns (f : WordFn) (hr : ∀ i j k l, f i j k l = f l k j i) :
    24 * (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
    weighted (orbitSum f) + 24 * orbitSum f 0 1 2 3 := by
  rw [← orbit_total]
  apply pattern_sum
  · intro τ i j k l
    exact Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : Equiv.Perm Label => f (σ i) (σ j) (σ k) (σ l))
  · intro i j k l
    exact Finset.sum_congr rfl fun σ _ => hr _ _ _ _

variable (A : Label → E →L[𝕜] E)

private def wordNorm (i j k l : Label) := ‖A i * A j * A k * A l‖

private theorem sum_F :
    (∑ σ : Equiv.Perm Label, F (A (σ 0)) (A (σ 1)) (A (σ 2)) (A (σ 3))) =
    weighted (orbitSum (wordNorm A)) := by
  simp only [F, weighted, orbitSum, wordNorm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Average the local bound over all orders. -/
theorem average_gap [FiniteDimensional 𝕜 E] (h : ∀ i, (A i).IsPositive)
    (hloc : ∀ σ : Equiv.Perm Label,
      4 * F (A (σ 0)) (A (σ 1)) (A (σ 2)) (A (σ 3)) ≥
      927 * ‖A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)‖ + H A) :
    1024 * (W A - D A) ≥ H A - D A := by
  have := FiniteDimensional.complete 𝕜 E
  have hr (i j k l : Label) : wordNorm A i j k l = wordNorm A l k j i := by
    unfold wordNorm
    rw [← norm_star (A i * A j * A k * A l)]
    simp only [star_mul, (h i).isSelfAdjoint.star_eq, (h j).isSelfAdjoint.star_eq,
      (h k).isSelfAdjoint.star_eq, (h l).isSelfAdjoint.star_eq, mul_assoc]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hloc σ
  have hc : (Finset.univ : Finset (Equiv.Perm Label)).card = 24 := by
    norm_num [Fintype.card_perm, Label, Nat.factorial]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_F,
    Finset.sum_const, hc, nsmul_eq_mul] at hs
  change 927 * orbitSum (wordNorm A) 0 1 2 3 + (↑(24 : ℕ) : ℝ) * H A ≤
    4 * weighted (orbitSum (wordNorm A)) at hs
  change 1024 * ((∑ i, ∑ j, ∑ k, ∑ l, wordNorm A i j k l) / 256 -
    orbitSum (wordNorm A) 0 1 2 3 / 24) ≥ H A - orbitSum (wordNorm A) 0 1 2 3 / 24
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs, orbit_patterns (wordNorm A) hr]

end Four
