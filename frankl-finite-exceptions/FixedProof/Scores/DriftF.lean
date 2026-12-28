module

public import FixedProof.Scores.DriftD
public import FixedProof.Scores.DriftE

@[expose] public section

/-! Lemma 43 (b), first claim: `M(g) = E T g(Y₀) + O(S²/m)` for smooth `g`. -/
open Finset
open scoped Pointwise BigOperators

namespace Last.Sc
variable {n m d K r t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- **Lemma 43 (b), first claim**, for any smooth `G` of the score: `Σ_j E (f_j - s_j) G(Z_j) = E T G(Z₀) + O(S²/m) (G₁ ‖c‖ + G₂ ‖c‖²)`. -/
theorem lemma43b_first (c : Cut r n t u d m K h η F) {A L : ℕ} (hL : L ≤ A) (hA : (A : ℝ) ≤ m / (64 * r)) {T : Equiv.Perm (Fin n) → ℤ}
    (hT : ∀ σ ∈ sides n m, -(A : ℤ) ≤ T σ ∧ T σ ≤ L) {f : ℤ → Finset (Fin n) → ℝ} (f0 : ∀ j X, 0 ≤ f j X) (f1 : ∀ j X, f j X ≤ 1)
    (hf : ∀ σ ∈ sides n m, ∀ j ∈ Ioc (-(A : ℤ)) (L : ℤ), (if j ≤ T σ then (1 : ℝ) else 0) = f j (chain m d σ (rank K j)))
    {S C₀ : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C₀)
    (h2 : avg n m (fun σ => |(T σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2) (h5 : avg n m (fun σ => |(T σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5)
    {e : Fin n → ℝ} (he : Centred m e) {G G' : ℝ → ℝ} {G₁ G₂ : ℝ} (h1 : 0 ≤ G₁) (h3 : 0 ≤ G₂) (g1 : ∀ x, |G' x| ≤ G₁)
    (g2 : ∀ x y, |G y - G x - G' x * (y - x)| ≤ G₂ * (y - x) ^ 2) :
    |∑ j ∈ Ioc (-(A : ℤ)) (L : ℤ), avg n m (fun σ => (f j (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * G (lin e (chain m d σ (rank K j)))) -
      avg n m fun σ => (T σ : ℝ) * G (lin e (chain m d σ K))| ≤
      40 * r * (2 * C₀ + 16) * (S ^ 2 / m) * (2 * G₁ * √(normSq e) + 8 * G₂ * normSq e) := by
  have m0 := c.m0'
  have N0 := normSq_nonneg e
  set E := 2 * G₁ * √(normSq e) + 8 * G₂ * normSq e
  have E0 : 0 ≤ E := by positivity
  let α : ℤ → Finset (Fin n) → ℝ := fun j X => f j X - if j ≤ 0 then 1 else 0
  have hα : ∀ j X, |α j X| ≤ 1 := fun j X => by
    have := f0 j X; have := f1 j X
    simp only [α]; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have ea : ∀ σ ∈ sides n m, ∀ j ∈ Ioc (-(A : ℤ)) (L : ℤ), α j (chain m d σ (rank K j)) = aj (T σ) j := fun σ hσ j hj => by
    simp only [α, aj]; rw [hf σ hσ j hj]
  have e1 : avg n m (fun σ => (T σ : ℝ) * G (lin e (chain m d σ K))) =
      ∑ j ∈ Ioc (-(A : ℤ)) (L : ℤ), avg n m fun σ => α j (chain m d σ (rank K j)) * G (lin e (chain m d σ K)) := by
    rw [← avg_sum]
    refine avg_congr fun σ hσ => ?_
    rw [← sum_mul, sum_congr rfl (ea σ hσ), aj_sum hL (hT σ hσ).1 (hT σ hσ).2]
  rw [e1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have Km : K ≤ m := by
    have h1 := c.hm; have h2 := c.hr; nlinarith
  calc _ ≤ ∑ j ∈ Ioc (-(A : ℤ)) (L : ℤ), 40 * r * |(j : ℝ)| / m * √(avg n m fun σ => |aj (T σ) j|) * E := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_Ioc.mp hj
        have jA : |(j : ℝ)| ≤ A := by rw [abs_le]; exact ⟨by exact_mod_cast hj'.1.le, by exact_mod_cast hj'.2.trans (by exact_mod_cast hL)⟩
        obtain ⟨a1, a2, a3, a4⟩ := shares c (jA.trans hA)
        have key := start_drift a1 a2 Km c.hKd c.hdm he (hα j) h1 h3 g1 g2 a3 a4
        have k1 : avg n m (fun σ => |α j (σ • start n m d (rank K j))|) = avg n m fun σ => |aj (T σ) j| :=
          avg_congr fun σ hσ => by rw [← chain_eq, ea σ hσ j hj]
        rw [k1, ← abs_neg, ← neg_one_mul, ← avg_mul] at key
        rw [← avg_sub]
        refine le_trans (le_of_eq ?_) key
        congr 1
        refine avg_congr fun σ _ => ?_
        simp only [α, chain_eq]; ring
    _ = 40 * r / m * E * ∑ j ∈ Ioc (-(A : ℤ)) (L : ℤ), |(j : ℝ)| * √(avg n m fun σ => |aj (T σ) j|) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ 40 * r / m * E * ((2 * C₀ + 16) * S ^ 2) := by gcongr; exact tail_sum hS hL h2 h5
    _ = _ := by ring

end Last.Sc
