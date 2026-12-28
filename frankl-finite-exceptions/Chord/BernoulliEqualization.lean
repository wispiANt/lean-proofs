module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! At fixed sum the average cutoff probability of two Bernoulli trials
is affine in their product. The absence of boundary maximizers forces
equal success parameters for a pair with the same weight. -/

namespace Chord

def bernoulliPairAverage (a₀ a₁ a₂ p q : ℝ) : ℝ :=
  (1-p)*(1-q)*a₀+(p*(1-q)+(1-p)*q)*a₁+p*q*a₂

theorem bernoulliPairAverage_eq (a₀ a₁ a₂ p q : ℝ) :
    bernoulliPairAverage a₀ a₁ a₂ p q =
      a₀+(p+q)*(a₁-a₀)+p*q*(a₀-2*a₁+a₂) := by
  unfold bernoulliPairAverage
  ring

theorem bernoulliPair_equal_of_no_boundary {a₀ a₁ a₂ p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hmax : ∀ r s : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → r+s = p+q →
      bernoulliPairAverage a₀ a₁ a₂ r s ≤ bernoulliPairAverage a₀ a₁ a₂ p q)
    (hboundary : ∀ r s : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → r+s = p+q →
      (r = 0 ∨ s = 1) →
      bernoulliPairAverage a₀ a₁ a₂ r s < bernoulliPairAverage a₀ a₁ a₂ p q) :
    p = q := by
  let c := a₀-2*a₁+a₂
  let t := (p+q)/2
  let r := max 0 (p+q-1)
  let s := p+q-r
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    linarith only [hp.2,hq.2]
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (max_le ?_ ?_), ?_⟩
    · linarith only [hp.1,hq.1]
    · linarith
    · have hh := le_max_right (0 : ℝ) (p+q-1)
      dsimp [s, r]
      linarith
  have hrs : r+s = p+q := by dsimp [s]; ring
  have hrlt : r < p := max_lt hp.1 (by linarith only [hq.2])
  have hbase : r = 0 ∨ s = 1 := by
    rcases le_total (p+q-1) 0 with h | h
    · exact Or.inl (max_eq_left h)
    · right
      dsimp [s, r]
      rw [max_eq_right h]
      ring
  have hboundary' := hboundary r s hr hs hrs hbase
  rw [bernoulliPairAverage_eq, bernoulliPairAverage_eq, hrs] at hboundary'
  have hpos : 0 < p*q-r*s := by
    have he : p*q-r*s = (p-r)*(q-r) := by dsimp [s]; ring
    rw [he]
    exact mul_pos (sub_pos.mpr hrlt) (sub_pos.mpr (max_lt hq.1 (by linarith only [hp.2])))
  have hc : 0 < c := by
    have he : 0 < (p*q-r*s)*c := by dsimp [c]; linarith only [hboundary']
    exact pos_of_mul_pos_right he hpos.le
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [t]; linarith only [hp.1,hq.1], by dsimp [t]; linarith only [hp.2,hq.2]⟩
  have hsum : t+t = p+q := by dsimp [t]; ring
  have hmean := hmax t t ht ht hsum
  rw [bernoulliPairAverage_eq, bernoulliPairAverage_eq, hsum] at hmean
  by_contra hne
  have hsq : 0 < (p-q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have he : t*t-p*q = (p-q)^2/4 := by dsimp [t]; ring
  have hprod := mul_pos (he.symm ▸ div_pos hsq (by norm_num)) hc
  dsimp [c] at hprod
  linarith only [hmean,hprod]

end Chord
