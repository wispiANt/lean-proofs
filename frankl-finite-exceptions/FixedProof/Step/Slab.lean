module

public import FixedProof.Step.Width
public import FixedProof.Step.Swap

@[expose] public section

/-! The counts in the slabs, and two large slabs are impossible (Proposition 36, (i)). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem lin_slab {a b : ℕ} (ha : a ≤ m) (X : Finset (Fin n)) :
    lin (slab m a b) X = ((X ∩ seg n (m - a) m).card : ℝ) - (X ∩ seg n m (m + b)).card := by
  classical
  have e : ∀ x : Fin n, slab m a b x = (if x ∈ seg n (m - a) m then 1 else 0) - if x ∈ seg n m (m + b) then 1 else 0 := fun x => by
    simp only [mem_seg]; unfold slab; split_ifs <;> first | omega | norm_num
  unfold lin
  rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_boole, sum_boole, filter_mem_eq_inter, filter_mem_eq_inter]

/-- the exceptional sets of (11.1) -/
def Bad (r m K a b : ℕ) (F : Finset (Finset (Fin n))) (θ : ℝ) (X : Finset (Fin n)) : Prop :=
  (X ∈ F ∧ lin (slab m a b) X - ((a : ℝ) - b) / r ≤ ((X ∩ inside n m).card : ℝ) - K - θ) ∨
  (X ∉ F ∧ ((X ∩ inside n m).card : ℝ) - K - 1 + θ ≤ lin (slab m a b) X - ((a : ℝ) - b) / r)

namespace Cut

/-- **(11.1)** for any event that forces a deviation `θ` -/
theorem bad_le (c : Cut r n t u d m K h η F) {a b : ℕ} (ha : a ≤ m) (hb : m + b ≤ n) {T : Equiv.Perm (Fin n) → ℝ} {E θ : ℝ} (hθ : 0 < θ)
    (hE : avg n m (fun σ => (T σ - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r)) ^ 2) ≤ E)
    {j : ℤ} {M : ℕ} (hj : |j| ≤ M) (hMK : M ≤ K) (hMd : K + M ≤ d) (B : Finset (Fin n) → Prop)
    (hB : ∀ σ ∈ sides n m, B (chain m d σ (rank K j)) → θ ≤ |T σ - (lin (slab m a b) (chain m d σ (rank K j)) - ((a : ℝ) - b) / r)|) :
    pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ B X) ≤ weight n d m (rank K j) * ((2 * E + 16 * M ^ 2 * (a + b) / m) / θ ^ 2) := by
  have h1 := c.slab_shift ha hb hj hMK hMd
  have hdm := c.hdm; have hm := c.hm; have hr := c.hr
  have h8 : 3 * K ≤ r * K := by gcongr
  have hj' := abs_le.mp hj
  have hKm : K + M ≤ m := by omega
  refine pr_rank_sq c.mn (by unfold rank; omega) (by unfold rank; omega) (by unfold rank; omega) B hθ hB ?_
  have e : ∀ σ, T σ - (lin (slab m a b) (chain m d σ (rank K j)) - ((a : ℝ) - b) / r) =
      (T σ - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r)) + (lin (slab m a b) (chain m d σ K) - lin (slab m a b) (chain m d σ (rank K j))) := fun σ => by ring
  simp only [e]
  refine (avg_add_sq _ _).trans ?_
  have e2 : avg n m (fun σ => (lin (slab m a b) (chain m d σ K) - lin (slab m a b) (chain m d σ (rank K j))) ^ 2) =
      avg n m (fun σ => (lin (slab m a b) (chain m d σ (rank K j)) - lin (slab m a b) (chain m d σ K)) ^ 2) := avg_congr fun σ _ => by ring
  rw [e2]
  have : 16 * (M : ℝ) ^ 2 * (a + b) / m = 2 * (8 * M ^ 2 * (a + b) / m) := by ring
  rw [this]; linarith

/-- deviations of the number of selected labels in a set `Q` of one side, at a rank near `K` -/
theorem slab_dev (c : Cut r n t u d m K h η F) {Q : Finset (Fin n)} (hQ : Q ⊆ inside n m ∨ Q ⊆ (inside n m)ᶜ) {p : ℕ} {D y : ℝ} (hD : 0 < D)
    (hp : |(p : ℝ) - K| ≤ y) (h1 : p ≤ m) (h2 : p ≤ d) (h3 : d - p ≤ n - m) (hs : Q.card * (2 * h + 2 * y / m) ≤ D / 2) :
    pr n d (fun X => (X ∩ inside n m).card = p ∧ D ≤ |((X ∩ Q).card : ℝ) - Q.card / r|) ≤ weight n d m p * (4 * Q.card / D ^ 2) := by
  obtain ⟨hm1, hn1, _⟩ := c.shares (by have := c.η1; linarith)
  obtain ⟨s1, s2⟩ := c.share_h
  have m0 := c.m0'; have N0 := c.N0'; have hN := c.hN; have η1 := c.η1
  have y0 : 0 ≤ y := (abs_nonneg _).trans hp
  have key : ∀ ρ : ℝ, ((Q ⊆ inside n m ∧ ρ = (p : ℝ) / m) ∨ (Q ⊆ (inside n m)ᶜ ∧ ρ = ((d - p : ℕ) : ℝ) / (n - m : ℕ))) → |ρ - 1 / r| ≤ 2 * h + 2 * y / m →
      pr n d (fun X => (X ∩ inside n m).card = p ∧ D ≤ |((X ∩ Q).card : ℝ) - Q.card / r|) ≤ weight n d m p * (4 * Q.card / D ^ 2) := fun ρ hρ hρ' => by
    refine le_trans (pr_mono fun X _ hX => ⟨hX.1, ?dev⟩) ((count_dev hm1 hn1 h1 h2 h3 hρ (y := D / 2) (by positivity)).trans_eq (by rw [div_pow]; field_simp; norm_num))
    case dev =>
      have g1 : |ρ * Q.card - Q.card / r| ≤ D / 2 := by
        rw [show ρ * Q.card - Q.card / r = Q.card * (ρ - 1 / r) by ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q.card)]
        exact (mul_le_mul_of_nonneg_left hρ' (by positivity)).trans hs
      have g2 := abs_sub_abs_le_abs_sub (((X ∩ Q).card : ℝ) - Q.card / r) (ρ * Q.card - Q.card / r)
      rw [show ((X ∩ Q).card : ℝ) - Q.card / r - (ρ * Q.card - Q.card / r) = (X ∩ Q).card - ρ * Q.card by ring] at g2
      linarith [hX.2]
  have b1 : y / m ≤ 2 * y / m := by gcongr; linarith
  rcases hQ with hQ | hQ
  · refine key _ (.inl ⟨hQ, rfl⟩) ?_
    rw [show (p : ℝ) / m - 1 / r = (K / m - 1 / r) + (p - K) / m by ring]
    refine (abs_add_le _ _).trans (add_le_add s1 ?_)
    rw [abs_div, abs_of_pos m0]; exact le_trans (by gcongr) b1
  · refine key _ (.inr ⟨hQ, rfl⟩) ?_
    rw [Nat.cast_sub h2]; rw [Nat.cast_sub c.hKd] at s2
    have N0'' : (0 : ℝ) < (n - m : ℕ) := by rw [c.N_cast]; exact N0
    rw [show ((d : ℝ) - p) / (n - m : ℕ) - 1 / r = ((d - K) / (n - m : ℕ) - 1 / r) + (K - p) / (n - m : ℕ) by ring]
    refine (abs_add_le _ _).trans (add_le_add s2 ?_)
    rw [abs_div, abs_of_pos N0'', abs_sub_comm, div_le_div_iff₀ N0'' m0, c.N_cast]
    have g1 := mul_le_mul_of_nonneg_right hp m0.le
    have g2 : y * m ≤ y * (2 * (n - m)) := mul_le_mul_of_nonneg_left (by nlinarith) y0
    linarith

/-- the ranks `K - i` exist -/
theorem rank_down (c : Cut r n t u d m K h η F) {i : ℕ} (hs : 1000000 * r * η ≤ 1) (hi : i * HH h m ≤ 1) :
    i ≤ K ∧ K + i ≤ m ∧ K + i ≤ d ∧ d - (K - i) ≤ n - m ∧ Real.exp (-(2000 * r ^ 2)) * weight n d m K ≤ weight n d m (K - i) ∧
      weight n d m (K - i) ≤ Real.exp (2000 * r ^ 2) * weight n d m K ∧ Real.exp (-(2000 * r ^ 2)) * weight n d m K ≤ weight n d m (K + i) ∧
      weight n d m (K + i) ≤ Real.exp (2000 * r ^ 2) * weight n d m K := by
  have h1 := c.near_hη' hs
  obtain ⟨g1, g2, g3, _⟩ := c.log_near le_rfl h1 hi
  have w1 := c.weight_near le_rfl h1 hi (.inr rfl)
  have w2 := c.weight_near le_rfl h1 hi (.inl rfl)
  simp only [one_pow, mul_one] at w1 w2
  have := c.hdm
  exact ⟨g3, g1, g2, by omega, w1.1, w1.2.1, w2.1, w2.2.1⟩

end Cut
end Last
