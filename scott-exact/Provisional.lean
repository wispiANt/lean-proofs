module

public import Criterion

@[expose] public section

/-! Section 4. Convert the price-adjusted blue objective into the
hypothesis of the rounding criterion. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

def provisional (Q : Finset V) (p h : ℝ) (i : V) := if i ∈ Q then p/h else 0

def mass (r : ℕ) (w : Finset V → ℝ) (Q : Finset V) (p h τ : ℝ) (S : Finset V) :=
  if S ⊆ Q then 2^r * w S * p^r / (τ * h^S.card) else 0

def overlap (r : ℕ) (T : Family V) (w : Finset V → ℝ) (Q : Finset V)
    (p h τ : ℝ) (U : Finset V) :=
  ∑ S ∈ T, if Disjoint S U then 0 else mass r w Q p h τ S

def charge (r : ℕ) (T : Family V) (w z : Finset V → ℝ) (Q : Finset V) (p h τ R : ℝ) :=
  ∑ U ∈ T, term r z (blue (provisional Q p h)) (1-p) U *
    (1+R * overlap r T w Q p h τ U)

variable {r : ℕ} {T : Family V} {w z : Finset V → ℝ} {Q : Finset V} {p h τ R : ℝ}

lemma mass_eq {S : Finset V} (hs : S.card ≤ r) (hh : 0 < h) (ht : 0 < τ) :
    term r w (provisional Q p h) p S = τ * mass r w Q p h τ S := by
  unfold term mass
  by_cases hS : S ⊆ Q
  · have hprod : ∏ i ∈ S, provisional Q p h i = (p/h)^S.card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => ite_eq_left (hS hi)
    rw [ite_eq_left hS,hprod,div_pow]
    have he : p^S.card * p^(r-S.card) = p^r := by rw [← pow_add,Nat.add_sub_of_le hs]
    field_simp
    rw [mul_assoc,he]
  · rw [ite_eq_right hS]
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hS
    rw [prod_eq_zero hi (show provisional Q p h i = 0 from ite_eq_right hi')]
    ring

lemma cov_eq (ht : ∀ S ∈ T, S.card < r) (hh : 0 < h) (hτ : 0 < τ) :
    cov r T w z (provisional Q p h) p =
      τ * ∑ U ∈ T, term r z (blue (provisional Q p h)) (1-p) U *
        overlap r T w Q p h τ U := by
  rw [cov,sum_comm,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [overlap,mul_sum,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [mass_eq (ht S hs).le hh hτ]
  split <;> ring

lemma charge_eq (ht : ∀ S ∈ T, S.card < r) (hh : 0 < h) (hτ : 0 < τ) :
    charge r T w z Q p h τ R = blu r T z p (provisional Q p h) +
      R/τ * cov r T w z (provisional Q p h) p := by
  rw [cov_eq ht hh hτ, ← mul_assoc,div_mul_cancel₀ _ hτ.ne',blu,traceLoad,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  unfold term
  ring

/-- A provisional set at its root, with the charge at most one,
suffices. There is no price condition at an integral root. -/
theorem of_charge [Fintype V] (hr : 2 ≤ r)
    (ht : ∀ S ∈ T, S.card < r) (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hh : p ≤ h) (hτ : τ ∈ Set.Ioc (0:ℝ) 1)
    (hR : 0 ≤ R) (hprice : p < h → Ceiling (r-1) (p/(1-p)) (1-τ) (R/τ))
    (root : ∑ S ∈ T, mass r w Q p h τ S = 1)
    (cost : charge r T w z Q p h τ R ≤ 1) :
    ∃ (x : V → ℝ) (q : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      2^r * traceLoad r T w x q ≤ 1 ∧ 2^r * traceLoad r T z (blue x) (1-q) ≤ 1 := by
  have hh' := hp.1.trans_le hh
  let b := provisional Q p h
  have hx : valid b := by
    intro i
    unfold b provisional
    split
    · exact ⟨div_nonneg hp.1.le hh'.le,(div_le_one hh').mpr hh⟩
    · simp
  have he : red r T w p b = τ := by
    rw [red,traceLoad,mul_sum]
    calc
      _ = τ * ∑ S ∈ T, mass r w Q p h τ S := by
        rw [mul_sum]
        exact sum_congr rfl fun S hs => mass_eq (ht S hs).le hh' hτ.1
      _ = τ := by rw [root,mul_one]
  rw [charge_eq ht hh' hτ.1] at cost
  have hk := div_nonneg hR hτ.1.le
  rcases hh.eq_or_lt with h | h
  · refine ⟨b,p,?_,⟨hp.1.le,hp.2.le⟩,he.le.trans hτ.2,?_⟩
    · intro i
      unfold b provisional
      rw [h,div_self hh'.ne']
      split <;> simp
    · exact (le_add_of_nonneg_right (mul_nonneg hk
        (cov_nn hw hz hx ⟨hp.1.le,hp.2.le⟩))).trans cost
  obtain ⟨x,q,hx',_,hq,h1,h2⟩ := criterion (n := r-1) (by omega) (by omega)
    ht hw hz hx hp hk (he.le.trans hτ.2) (by rw [he]; exact hprice h) cost
  exact ⟨x,q,hx',hq,h1,h2⟩

end TwoColours
