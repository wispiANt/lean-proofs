module

public import Entropy

@[expose] public section

noncomputable section
namespace Barvinok
open Real Finset Equiv

/-- The one-row estimate after averaging orders. The theorem `row_estimate` in Row.lean proves it for the Gamma envelope. -/
def RowEstimate (B : ℝ → ℝ) : Prop :=
  ∀ {n : ℕ} (q : Fin n → ℝ), (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
    rowBound q ≤ ∑ j, q j * (B (q j) - 1 - log (q j))

/-- The scalar tangent comparison, including its strictness. -/
def Comparison (B : ℝ → ℝ) (s β : ℝ) : Prop :=
  ∀ q a, 0 ≤ q → q ≤ 1 → 0 ≤ a → a ≤ 1 → (a = 0 → q = 0) →
    0 ≤ slack B s β q a ∧ (slack B s β q a = 0 → q = a ∧ (a = 0 ∨ a = s))

variable {n g k : ℕ} {s β : ℝ} {B : ℝ → ℝ}

theorem reduction (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1) (hg : budget A ≤ s*n)
    (hb : 0 < β) (hr : RowEstimate B) (hc : Comparison B s β) :
    A.permanent ≤ exp (n * (B s - 1)) ∧
    (A.permanent = exp (n * (B s - 1)) →
      (∀ j, ∑ i, A i j = 1) ∧ (∀ i j, A i j = 0 ∨ A i j = s) ∧ PairLaw A) := by
  by_cases hp : 0 < A.permanent
  · let Q := marginal (gibbs A)
    have ht := normalized A hp
    have pf (σ) : 0 ≤ gibbs A σ :=
      div_nonneg (prod_nonneg fun i _ => hn i (σ i)) hp.le
    have hq (i j) : 0 ≤ Q i j := mass_nonneg (gibbs A) (fun σ => σ i) pf j
    have qr := marginal_rows _ ht
    have ord := random_order _ pf ht
    have re := sum_le_sum (s := univ) (fun i _ => hr (Q i) (hq i) (qr i))
    have he := (entropy_to_contribution A B hp ha).mp (ord.1.trans re)
    have hcomp (i j) := hc (Q i j) (A i j) (hq i j)
      ((single_le_sum (fun l _ => hq i l) (mem_univ j)).trans_eq (qr i)) (hn i j)
      ((single_le_sum (fun l _ => hn i l) (mem_univ j)).trans_eq (ha i))
      (marginal_support A i j)
    have agg := aggregate ha qr hg hb (fun i j => (hcomp i j).1) he
    refine ⟨(log_le_iff_le_exp hp).mp agg.1, fun h => ?_⟩
    have heq := agg.2 (by rw [h, log_exp])
    have contact (i j) := (hcomp i j).2 (heq.2.2 i j)
    have e : Q = A := Matrix.ext fun i j => (contact i j).1
    have he' := (entropy_eq_contribution A B hp ha).mpr heq.2.1
    have eqord := le_antisymm ord.1 (re.trans_eq he'.symm)
    refine ⟨?_, fun i j => (contact i j).2, ?_⟩
    · have H : ∀ j, ∑ i, Q i j = 1 := marginal_cols _ ht
      rwa [e] at H
    · have H : PairLaw Q := ord.2 eqord
      rwa [e] at H
  · have h := lt_of_le_of_lt (le_of_not_gt hp) (exp_pos ((n : ℝ) * (B s - 1)))
    exact ⟨h.le, fun e => (h.ne e).elim⟩

theorem exact_of_estimates (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1) (hg : budget A ≤ g)
    (hsize : n = g*k) (hk : 0 < k)
    (hb : 0 < β) (hr : RowEstimate B) (hc : Comparison B (k : ℝ)⁻¹ β)
    (hf : B (k : ℝ)⁻¹ = 1 - log k + log (Nat.factorial k) / k) :
    A.permanent ≤ ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ∧
    (A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ↔
      ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c) := by
  have he : (k : ℝ)⁻¹ * n = g := by rw [hsize, Nat.cast_mul]; field_simp
  have h := reduction A hn ha (hg.trans_eq he.symm) hb hr hc
  have ef : exp (n * (B (k : ℝ)⁻¹ - 1)) = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by
    rw [hf, hsize, factorial_conversion hk]
  rw [ef] at h
  refine ⟨h.1, fun eq => ?_, ?_⟩
  · obtain ⟨col,entry,law⟩ := h.2 eq
    exact rigidity A hk hsize ha col entry law
  · rintro ⟨r,c,rfl⟩
    exact permanent_blocks r c
end Barvinok
