module

public import FixedProof.ProjectedTail
public import FixedProof.Scores.SizeD

@[expose] public section

open Finset

namespace Last.Signs

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- The normalized mass allowance and drift in the finite Lemma 44. -/
noncomputable def sizeAllowance (T : Equiv.Perm (Fin n) → ℤ)
    (r m : ℕ) (h η loss : ℝ) : ℝ :=
  h / v r * avg n m (fun σ => (T σ : ℝ) * (T σ + 1)) + loss +
    Sc.Csz r * avg n m (fun σ => |(T σ : ℝ)| * Sc.Er m h η |(T σ : ℝ)|)

theorem clipped_size (cut : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1)
    {B L : ℕ} (hLB : L ≤ B) (hB3 : (B : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (hB1 : (B : ℝ) ≤ m / (32 * r)) {T : Equiv.Perm (Fin n) → ℤ}
    (hT : ∀ σ ∈ sides n m, -(B : ℤ) ≤ T σ ∧ T σ ≤ L) {loss : ℝ}
    (mass : -(loss * weight n d m K) ≤ ∑ j ∈ Ioc (-(B : ℤ)) L,
      weight n d m (rank K j) *
        (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0)) :
      -((r : ℝ) * sizeAllowance T r m h η loss) ≤
        (r : ℝ) * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) := by
  have proof := Sc.lemma44 cut hP hLB hB3 hB1 hT mass
  have scaled := mul_le_mul_of_nonneg_left proof (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  calc
    _ = (r : ℝ) * (-(h / v r) * avg n m (fun σ => (T σ : ℝ) * (T σ + 1)) -
        loss - Sc.Csz r * avg n m (fun σ => |(T σ : ℝ)| * Sc.Er m h η |(T σ : ℝ)|)) := by
      unfold sizeAllowance
      ring
    _ ≤ _ := scaled

/-- Insert the actual finite Lemma 44 in (18.9) for any cutoff in its
clip, including the modified cutoff when its mass allowance is supplied. -/
theorem mean_from_lemma44 (cut : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1)
    {B L : ℕ} (hLB : L ≤ B) (hB3 : (B : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (hB1 : (B : ℝ) ≤ m / (32 * r)) {T : Equiv.Perm (Fin n) → ℤ}
    (hT : ∀ σ ∈ sides n m, -(B : ℤ) ≤ T σ ∧ T σ ≤ L) {loss : ℝ}
    (mass : -(loss * weight n d m K) ≤ ∑ j ∈ Ioc (-(B : ℤ)) L,
      weight n d m (rank K j) *
        (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0))
    {α : Type*} (G : Finset α) (y : α → ℝ) (hG : G.Nonempty)
    {κ M err : ℝ} (hκ : κ < 1)
    (comparison : r * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) -
      (1 - κ) * mean G y ≤ err)
    (small : err + r * sizeAllowance T r m h η loss ≤ (1 - κ) * M) :
    -M * G.card ≤ ∑ x ∈ G, y x := by
  exact mean_lower G y hG hκ (clipped_size cut hP hLB hB3 hB1 hT mass) comparison small

/-- The squared sign-tail input to the rounding step after substituting
the finite size inequality for the modified cutoff. -/
theorem projected_tail_from_lemma44 (cut : Cut r n t u d m K h η F)
    (hP : h * √(m : ℝ) ≤ 1) {B L : ℕ} (hLB : L ≤ B)
    (hB3 : (B : ℝ) ^ 3 ≤ (m : ℝ) ^ 2) (hB1 : (B : ℝ) ≤ m / (32 * r))
    {T : Equiv.Perm (Fin n) → ℤ} (hT : ∀ σ ∈ sides n m, -(B : ℤ) ≤ T σ ∧ T σ ≤ L)
    {loss : ℝ} (mass : -(loss * weight n d m K) ≤ ∑ j ∈ Ioc (-(B : ℤ)) L,
      weight n d m (rank K j) *
        (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0))
    {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α) (y y₀ : α → ℝ)
    {μ C κ err : ℝ} (hμ : 0 < μ) (hκ : κ < 1) (bound : ∀ x, -C ≤ y x)
    (small : err + r * sizeAllowance T r m h η loss ≤ (1 - κ) * (1 / 16))
    (hole : ∀ G ⊆ I, μ ≤ (G.card : ℝ) →
      r * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) -
        (1 - κ) * mean G y ≤ err)
    (repeatLabel : ∀ G ⊆ Iᶜ, μ ≤ (G.card : ℝ) →
      r * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) -
        (1 - κ) * mean G y ≤ err) :
    (∑ x ∈ univ.filter (fun x => y₀ x < -(1 / 4)), y₀ x ^ 2) ≤
      4 * μ * C ^ 2 + 4 * ∑ x, (y x - y₀ x) ^ 2 := by
  exact projected_tail I y y₀ hμ hκ bound (clipped_size cut hP hLB hB3 hB1 hT mass)
    small hole repeatLabel

end Last.Signs
