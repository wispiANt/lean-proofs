module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Moments
public import Joined.LastTools.Slice
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Scores.DriftA
public import FixedProof.Last.CrossAvg
public import Joined.LastTools.SlicePair

@[expose] public section

/-! The drift of a smooth function of the score in one step of `|j|` ranks, given the set of rank `j` (Lemma 43, telescoping). -/
open Finset LastTools
open scoped Pointwise BigOperators

namespace Last.Sc
variable {n m : ℕ} {X Q Q' J J' : Finset (Fin n)}

theorem abs_avg (f : Equiv.Perm (Fin n) → ℝ) : |avg n m f| ≤ avg n m fun σ => |f σ| := by
  rw [abs_le]; constructor
  · have := avg_mono (n := n) (m := m) (f := fun σ => -1 * |f σ|) (g := f) fun σ _ => by linarith [neg_abs_le (f σ)]
    rw [avg_mul] at this; linarith
  · exact avg_mono fun σ _ => le_abs_self _

theorem avg_cs (f g : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => f σ * g σ) ≤ √(avg n m fun σ => f σ ^ 2) * √(avg n m fun σ => g σ ^ 2) := by
  rw [← Real.sqrt_mul (avg_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (avg_mul_sq_le f g)

theorem normSq_nonneg (c : Fin n → ℝ) : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _

theorem sum_smul (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (c : Fin n → ℝ) : ∑ x ∈ σ • Q, c x = ∑ x ∈ Q, c (σ x) := by
  rw [smul_eq, sum_image fun x _ y _ h => σ.injective h]

/-- the fourth moment of the score of a set of places on one side -/
theorem side_four {I : Finset (Fin n)} (hI : IsSide n m I) (hQ : Q ⊆ I) {c : Fin n → ℝ} (hc : Centred m c) :
    avg n m (fun σ => (∑ x ∈ Q, c (σ x)) ^ 4) ≤ 9 * normSq c ^ 2 := by
  simp only [← sum_smul]
  rw [avg_side hI hQ fun Y => (∑ x ∈ Y, c x) ^ 4]
  have h0 := normSq_nonneg c
  have hcI : ∑ x ∈ I, c x = 0 := by rcases hI with rfl | rfl; exacts [hc.1, hc.2]
  have triv : (∀ Y ∈ powersetCard Q.card I, ∑ x ∈ Y, c x = 0) → 𝔼 Y ∈ powersetCard Q.card I, (∑ x ∈ Y, c x) ^ 4 ≤ 9 * normSq c ^ 2 := fun h => by
    rw [expect_congr rfl fun Y hY => by rw [h Y hY, zero_pow four_ne_zero]]
    simp; positivity
  rcases Nat.eq_zero_or_pos Q.card with h1 | h1
  · exact triv fun Y hY => by rw [card_eq_zero.mp ((mem_powersetCard.mp hY).2.trans h1), sum_empty]
  rcases (card_le_card hQ).eq_or_lt with h2 | h2
  · exact triv fun Y hY => by
      obtain ⟨a1, a2⟩ := mem_powersetCard.mp hY
      rw [eq_of_subset_of_card_le a1 (by omega), hcI]
  refine (smean_pow_four h1 h2 hcI).trans ?_
  have a1 : ∑ x ∈ I, c x ^ 2 ≤ normSq c := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have a2 : 0 ≤ ∑ x ∈ I, c x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a3 := vfac_le h1 h2
  have a4 := (vfac_pos h1 h2).le
  calc _ ≤ 6 * (1 / 2) * normSq c ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (normSq c)]

/-- one cell, first order -/
theorem cell_one (q : Cell m X Q) (hI : ∃ I, IsSide n m I ∧ Q ⊆ I) (hJ : J ⊆ Q) {c : Fin n → ℝ} (hc : Centred m c) {a f : Finset (Fin n) → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (ha : ∀ X, |a X| ≤ 1) (hf : ∀ X, |f X| ≤ G * |a X|) :
    |avg n m fun σ => f (σ • X) * ∑ x ∈ J, c (σ x)| ≤ (J.card : ℝ) / Q.card * √(avg n m fun σ => |a (σ • X)|) * (2 * G * √(normSq c)) := by
  obtain ⟨I, hI, hQ⟩ := hI
  have N0 := normSq_nonneg c
  set p := avg n m fun σ => |a (σ • X)|
  have sq2 : avg n m (fun σ => |∑ x ∈ Q, c (σ x)| ^ 2) ≤ 4 * normSq c := by
    have h1 := avg_sq_le (n := n) (m := m) fun σ => |∑ x ∈ Q, c (σ x)| ^ 2
    have h2 : avg n m (fun σ => (|∑ x ∈ Q, c (σ x)| ^ 2) ^ 2) ≤ 9 * normSq c ^ 2 := by
      refine le_trans (le_of_eq (avg_congr fun σ _ => ?_)) (side_four hI hQ hc)
      rw [sq_abs]; ring
    exact le_of_sq_le_sq (h1.trans (h2.trans (by nlinarith [sq_nonneg (normSq c)]))) (by positivity)
  have b : |avg n m fun σ => f (σ • X) * ∑ x ∈ Q, c (σ x)| ≤ √p * (2 * G * √(normSq c)) := by
    refine (abs_avg _).trans ?_
    calc _ ≤ avg n m fun σ => G * (|a (σ • X)| * |∑ x ∈ Q, c (σ x)|) := avg_mono fun σ _ => by
          rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
      _ = G * avg n m fun σ => |a (σ • X)| * |∑ x ∈ Q, c (σ x)| := avg_mul _ _
      _ ≤ G * (√p * √(4 * normSq c)) := by
          refine mul_le_mul_of_nonneg_left ((avg_cs _ _).trans ?_) hG
          refine mul_le_mul (Real.sqrt_le_sqrt (avg_mono fun σ _ => ?_)) (Real.sqrt_le_sqrt sq2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [sq]; exact mul_le_of_le_one_left (abs_nonneg _) (ha _)
      _ = _ := by rw [show (4 : ℝ) * normSq c = 2 ^ 2 * normSq c by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [subset_empty.mp hJ]; simp
  have k0 : (0 : ℝ) < Q.card := by exact_mod_cast hne.card_pos
  have e : avg n m (fun σ => f (σ • X) * ∑ x ∈ J, c (σ x)) = (J.card : ℝ) / Q.card * avg n m fun σ => f (σ • X) * ∑ x ∈ Q, c (σ x) := by
    have := q.first hJ f c
    field_simp; linarith
  rw [e, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  gcongr

/-- one cell, second order -/
theorem cell_two (q : Cell m X Q) (hI : ∃ I, IsSide n m I ∧ Q ⊆ I) (hJ : J ⊆ Q) {c : Fin n → ℝ} (hc : Centred m c) {a : Finset (Fin n) → ℝ}
    (ha : ∀ X, |a X| ≤ 1) :
    avg n m (fun σ => |a (σ • X)| * (∑ x ∈ J, c (σ x)) ^ 2) ≤ (J.card : ℝ) / Q.card * √(avg n m fun σ => |a (σ • X)|) * (4 * normSq c) := by
  obtain ⟨I, hI, hQ⟩ := hI
  have N0 := normSq_nonneg c
  set p := avg n m fun σ => |a (σ • X)|
  have p0 : 0 ≤ p := avg_nonneg fun _ _ => abs_nonneg _
  have p1 : p ≤ 1 := (avg_mono fun σ _ => ha _).trans_eq (avg_const 1)
  have pp : p ≤ √p := Real.le_sqrt_of_sq_le (by nlinarith)
  refine (q.second hJ (f := fun X => |a X|) (fun _ => abs_nonneg _) c).trans ?_
  have b : avg n m (fun σ => |a (σ • X)| * (∑ x ∈ Q, c (σ x)) ^ 2) ≤ √p * (3 * normSq c) := by
    refine (avg_cs _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (avg_mono fun σ _ => ?_)) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [sq]; exact mul_le_of_le_one_left (abs_nonneg _) (ha _)
    · rw [Real.sqrt_le_left (by positivity)]
      calc _ = avg n m (fun σ => (∑ x ∈ Q, c (σ x)) ^ 4) := avg_congr fun σ _ => by ring
        _ ≤ _ := side_four hI hQ hc
        _ = _ := by ring
  set ρ := (J.card : ℝ) / Q.card
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast card_le_card hJ) (by positivity)
  calc _ ≤ ρ * (normSq c * √p) + ρ * (√p * (3 * normSq c)) := by
        refine add_le_add (by gcongr) (mul_le_mul (by nlinarith) b (avg_nonneg fun _ _ => by positivity) ρ0)
    _ = _ := by ring

/-- **The drift of one rank.** `X₀` arises from `X` by removing the places `J` and adding the places `J'`. `G` is smooth, `a` is a function of
the set with values in `[-1, 1]`. -/
theorem rank_drift (q : Cell m X Q) (q' : Cell m X Q') (hI : ∃ I, IsSide n m I ∧ Q ⊆ I) (hI' : ∃ I, IsSide n m I ∧ Q' ⊆ I) (hJ : J ⊆ Q) (hJ' : J' ⊆ Q')
    (hX : J ⊆ X) (hX' : Disjoint J' X) {c : Fin n → ℝ} (hc : Centred m c) {a : Finset (Fin n) → ℝ} (ha : ∀ X, |a X| ≤ 1) {G G' : ℝ → ℝ} {G₁ G₂ : ℝ}
    (h1 : 0 ≤ G₁) (h2 : 0 ≤ G₂) (g1 : ∀ x, |G' x| ≤ G₁) (g2 : ∀ x y, |G y - G x - G' x * (y - x)| ≤ G₂ * (y - x) ^ 2) :
    |avg n m fun σ => a (σ • X) * (G (lin c (σ • (X \ J ∪ J'))) - G (lin c (σ • X)))| ≤
      ((J.card : ℝ) / Q.card + (J'.card : ℝ) / Q'.card) * √(avg n m fun σ => |a (σ • X)|) * (2 * G₁ * √(normSq c) + 8 * G₂ * normSq c) := by
  have D : ∀ σ : Equiv.Perm (Fin n), lin c (σ • (X \ J ∪ J')) - lin c (σ • X) = ∑ x ∈ J', c (σ x) - ∑ x ∈ J, c (σ x) := fun σ => by
    unfold lin
    rw [sum_smul, sum_smul, sum_union (disjoint_of_subset_left sdiff_subset hX'.symm), ← sum_sdiff hX]; ring
  have b1 := cell_one q hI hJ hc (a := a) (f := fun X => a X * G' (lin c X)) h1 ha fun X => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (g1 _) (abs_nonneg _)
  have b1' := cell_one q' hI' hJ' hc (a := a) (f := fun X => a X * G' (lin c X)) h1 ha fun X => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (g1 _) (abs_nonneg _)
  have b2 := cell_two q hI hJ hc ha
  have b2' := cell_two q' hI' hJ' hc ha
  set p := avg n m fun σ => |a (σ • X)|
  have e : avg n m (fun σ => a (σ • X) * (G (lin c (σ • (X \ J ∪ J'))) - G (lin c (σ • X)))) =
      (avg n m (fun σ => a (σ • X) * G' (lin c (σ • X)) * ∑ x ∈ J', c (σ x)) - avg n m fun σ => a (σ • X) * G' (lin c (σ • X)) * ∑ x ∈ J, c (σ x)) +
      avg n m fun σ => a (σ • X) * (G (lin c (σ • (X \ J ∪ J'))) - G (lin c (σ • X)) - G' (lin c (σ • X)) * (lin c (σ • (X \ J ∪ J')) - lin c (σ • X))) := by
    rw [← avg_sub, ← avg_add]
    refine avg_congr fun σ _ => ?_
    rw [D]; ring
  have r : |avg n m fun σ => a (σ • X) * (G (lin c (σ • (X \ J ∪ J'))) - G (lin c (σ • X)) - G' (lin c (σ • X)) * (lin c (σ • (X \ J ∪ J')) - lin c (σ • X)))| ≤
      2 * G₂ * (avg n m (fun σ => |a (σ • X)| * (∑ x ∈ J', c (σ x)) ^ 2) + avg n m fun σ => |a (σ • X)| * (∑ x ∈ J, c (σ x)) ^ 2) := by
    rw [← avg_add, ← avg_mul]
    refine (abs_avg _).trans (avg_mono fun σ _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (g2 _ _) (abs_nonneg _)).trans ?_
    rw [D]
    set u := ∑ x ∈ J', c (σ x)
    set w := ∑ x ∈ J, c (σ x)
    have h3 : (u - w) ^ 2 ≤ 2 * (u ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (u + w)]
    calc _ ≤ |a (σ • X)| * (G₂ * (2 * (u ^ 2 + w ^ 2))) := by gcongr
      _ = _ := by ring
  rw [e]
  set ρ := (J.card : ℝ) / Q.card
  set ρ' := (J'.card : ℝ) / Q'.card
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1' b1)) (r.trans (mul_le_mul_of_nonneg_left (add_le_add b2' b2) (by positivity)))).trans_eq ?_)
  ring

end Last.Sc
