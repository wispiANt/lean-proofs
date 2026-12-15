module

public import Brualdi.Completion

@[expose] public section

namespace BipartiteFeedback

open Finset
variable {n : ℕ}

/-- In-neighbors in a digraph given by an arbitrary relation. -/
noncomputable def incoming (A : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => A u v)

/-- Out-neighbors in a digraph given by an arbitrary relation. -/
noncomputable def outgoing (A : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => A v u)

/-- Besides witnesses in the in-neighborhood, keep the head of the arc.
It contributes another half per incoming arc, since p(v,v) = 1/2. -/
private theorem incoming_slack (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S)
    (f : Fin n → Fin n → ℝ) (hn : ∀ i j, 0 ≤ f i j)
    (hs : ∀ i j, f i j + f j i = 1) (hd : ∀ i, f i v = 1/2) :
    (S.card : ℝ) * (S.card + 1 : ℝ) ≤ 2 * ∑ i ∈ S, ∑ j, f i j := by
  have hsq : (S.card : ℝ)^2 = 2 * ∑ i ∈ S, ∑ j ∈ S, f i j := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by simp [hs, sq]
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (s := S) (t := S) (f := fun i j => f j i), two_mul]
  calc
    _ = 2 * ∑ i ∈ S, ∑ j ∈ insert v S, f i j := by
      simp only [sum_insert hv, hd, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [hsq]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn i j)

/-- Sum a vertex function over the tails and heads of the arcs. -/
private theorem balanced_tails_heads (A : Fin n → Fin n → Prop)
    (hbal : ∀ v, (incoming A v).card = (outgoing A v).card) (M : Fin n → ℝ) :
    (∑ v, ∑ u ∈ incoming A v, M u) = ∑ v, ∑ _u ∈ incoming A v, M v := by
  classical
  calc
    _ = ∑ u, ∑ _v ∈ outgoing A u, M u := by
      simp only [incoming, outgoing, sum_filter]
      rw [sum_comm]
    _ = _ := by simp only [sum_const, hbal]

/-- Fractional feedback bound for a loopless Eulerian digraph.
Opposite arcs are allowed, and directed two-cycles must cost at least one.
The inequality is stated with the denominator 2n cleared. -/
theorem eulerian_fractional_feedback_bound
    (A : Fin n → Fin n → Prop) (L : Fin n → Fin n → ℝ)
    (hloop : ∀ v, ¬ A v v)
    (hbal : ∀ v, (incoming A v).card = (outgoing A v).card)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (k : ℕ) (v : ℕ → Fin n),
      2 ≤ k → v k = v 0 → Set.InjOn v (Set.Iio k) →
      (∀ i < k, A (v i) (v (i + 1))) →
      1 ≤ ∑ i ∈ range k, L (v i) (v (i + 1))) :
    (∑ v, ((incoming A v).card : ℝ) * ((incoming A v).card + 1 : ℝ)) ≤
      2 * (n : ℝ) * (∑ v, ∑ u ∈ incoming A v, L u v) := by
  classical
  obtain ⟨p, _, hs, ht, hdom⟩ := complete_lengths hloop hL hcycle
  let s (u v w : Fin n) := p u v + p v w - p u w
  let M (v : Fin n) := ∑ w, p v w
  have hsum (u v : Fin n) : (∑ w, s u v w) = n * p u v + M v - M u := by
    simp [s, M, sum_sub_distrib, sum_add_distrib]
  calc
    _ ≤ 2 * ∑ v, ∑ u ∈ incoming A v, ∑ w, s u v w := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => incoming_slack (incoming A v) v ?_
        (fun u w => s u v w) (fun _ _ => sub_nonneg.mpr (ht _ _ _)) ?_ ?_
      · exact fun hv => hloop v (mem_filter.mp hv).2
      · intro u w
        dsimp [s]
        linarith only [hs u v, hs w v, hs u w]
      · intro u
        dsimp [s]
        linarith only [hs v v]
    _ = 2 * (n : ℝ) * (∑ v, ∑ u ∈ incoming A v, p u v) := by
      simp only [hsum, sum_sub_distrib, sum_add_distrib, balanced_tails_heads A hbal M,
        add_sub_cancel_right, ← mul_sum, mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
        sum_le_sum fun u hu => hdom u v (mem_filter.mp hu).2) (by positivity)

/-- Averaging the squared degrees gives the arc-count form
m² + n m ≤ 2 n² L, with m the number of arcs. -/
theorem eulerian_fractional_feedback_arc_bound
    (A : Fin n → Fin n → Prop) (L : Fin n → Fin n → ℝ)
    (hloop : ∀ v, ¬ A v v)
    (hbal : ∀ v, (incoming A v).card = (outgoing A v).card)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (k : ℕ) (v : ℕ → Fin n),
      2 ≤ k → v k = v 0 → Set.InjOn v (Set.Iio k) →
      (∀ i < k, A (v i) (v (i + 1))) →
      1 ≤ ∑ i ∈ range k, L (v i) (v (i + 1))) :
    let m := ∑ v, ((incoming A v).card : ℝ)
    m^2 + n * m ≤ 2 * (n : ℝ)^2 * (∑ v, ∑ u ∈ incoming A v, L u v) := by
  intro m
  have hcs : m^2 ≤ (n : ℝ) * ∑ v, ((incoming A v).card : ℝ)^2 := by
    simpa [m] using sq_sum_le_card_mul_sum_sq
      (s := univ) (f := fun v => ((incoming A v).card : ℝ))
  have h := eulerian_fractional_feedback_bound A L hloop hbal hL hcycle
  simp only [mul_add, mul_one, ← sq, sum_add_distrib] at h
  unfold m at *
  linarith only [hcs, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end BipartiteFeedback
