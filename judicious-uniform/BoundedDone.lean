module

public import BoundedSmooth

@[expose] public section

open Set TwoColours MeasureTheory Finset
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

lemma weight_nn (hp : p ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    0 ≤ (P.rates R).weight P.clock b j p := by
  have h := P.rank
  have hh : 0 ≤ P.H p := by rw [P.H_eq hp]; exact le_max_left _ _
  have hb := P.hb
  have hq := sub_pos.mpr hp.2
  have he : 0 ≤ eta P.clock p := div_nonneg (sub_nonneg.mpr (P.clock.above p hp)) hq.le
  rw [weight_eq _ _ _ (by omega) j hp]
  change 0 ≤ P.H p / (2^r*b^r) * 2^r * (1-p)^(j+1) * eta P.clock p^j
  positivity

lemma survival (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ 1-P.clock.h p :=
  sub_nonneg.mpr ((P.clock.hm (Ioo_subset_Icc_self hp) (by simp) hp.2.le).trans_eq P.clock.h1)

lemma regular (hn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p) (j : ℕ) :
    Valid (Large.rate P.clock (P.rates R) b j) := by
  refine ⟨fun _ hp => (P.dens_int R hp.2 j).add (P.extra_int R hp.2 j),?_⟩
  intro p hp v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
  have hw := P.weight_nn R hp j
  have hr : 0 ≤ (P.rates R).R p := hn p hp
  have hd : 0 ≤ (P.rates R).dh v := (P.sn v).1
  have hs := P.survival hv'
  apply add_nonneg (le_max_left _ _)
  unfold Rates.extra refusal
  split <;> positivity

lemma late_nn (hn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p) (j : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    0 ≤ (P.rates R).late P.clock b j p := by
  have hz := (P.survival hp).trans (P.surv R j p)
  exact mul_nonneg (P.weight_nn R hp j) (mul_nonneg (hn p hp) (pow_nonneg hz _))

structure Certificate (budget : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p
  price : ∀ p ∈ Ioo (0:ℝ) 1, p < P.clock.h p →
    Ceiling (r-1) (p/(1-p)) (1-P.clock.τ p) (R p / P.clock.τ p)
  rows : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ i ≤ r-1-k,
    Checked P.clock P.density k i (Large.rate P.clock (P.rates R) b (k+i-1))
      ((P.rates R).late P.clock b) (budget k i)
  sum : ∀ k, 1 ≤ k → k ≤ r-1 → (∑ i ∈ range (r-1-k+1), budget k i) ≤ 2^r*a^r

theorem accepted {budget : ℕ → ℕ → ℝ} (ok : P.Certificate R budget) :
    ∃ q, Limits P.clock ((P.rates R).cost P.clock b) ((P.rates R).late P.clock b) q (2^r*a^r) :=
  limits P.mass (fun j _ => P.regular R ok.nn j)
    (fun j _ _ _ hp => P.late_nn R ok.nn j hp) budget ok.rows ok.sum

theorem scalar {budget : ℕ → ℕ → ℝ} (ok : P.Certificate R budget) : UnequalScalar r a b := by
  obtain ⟨q,hq⟩ := P.accepted R ok
  refine ⟨P.clock,P.rates R,q,?_,fun _ hp => P.tilt hp,P.smooth R,hq⟩
  intro p hp
  refine ⟨?_,?_,ok.nn p hp,ok.price p hp⟩
  · change 0 ≤ P.H p
    rw [P.H_eq hp]
    exact le_max_left _ _
  · change _ ≤ P.H p
    rw [P.H_eq hp]
    exact le_max_right _ _

end AllColours.Bounded.Data
