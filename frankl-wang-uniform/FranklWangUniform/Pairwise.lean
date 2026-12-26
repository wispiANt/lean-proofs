module

public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

/-- Density of the `i`-th threshold model for pairwise `t`-intersecting families. -/
def pairwiseModelDensity (d L t i : ℕ) : ℚ :=
  let M := d + L + t - 1
  let a := L + t - 1
  let W : Finset (Fin M) := univ.filter fun v => v.val < t + 2 * i
  density univ a ((layer M a).filter fun A => t + i ≤ (A ∩ W).card)

/-- A threshold model bounds the given pairwise `t`-intersecting family in density. -/
def PairwiseModelBound : Prop :=
  ∀ {d L t : ℕ}, 1 ≤ t → 1 ≤ L → L ≤ d →
    ∀ {F : Family (d + L + t - 1)}, Uniform (L + t - 1) F → PairwiseIntersecting t F →
      ∃ i < L, density univ (L + t - 1) F ≤ pairwiseModelDensity d L t i

/-- The two estimates for `A₂` and `A₃` required for the double-section surplus.
The numerator products are written in falling-factorial form. -/
def PairwiseRatioBound : Prop :=
  ∀ (p : EndpointParameters) (t : ℕ), t = 2 ∨ t = 3 →
    ∀ {F : Family (p.q + t - 1)}, Uniform (p.l + t - 1) F → PairwiseIntersecting t F →
      density univ (p.l + t - 1) F ≤
        ((p.l + t - 1).descFactorial t : ℚ) / ((p.q + t - 1).descFactorial t : ℚ) *
          (1 + (if t = 2 then 1 / 4 else 9 / 10) * p.l / (p.l + 2 : ℚ))

theorem pairwise_one_density {n a : ℕ} {F : Family n}
    (ha : 1 ≤ a) (hn : 2 * a ≤ n) (hu : Uniform a F) (hi : PairwiseIntersecting 1 F) :
    density univ a F ≤ (a : ℚ) / n := by
  have hSized : (F : Set (Finset (Fin n))).Sized a := fun _ hA => mem_layer.mp (hu hA)
  have hInter : (F : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB h
    have hc := hi A hA B hB
    rw [disjoint_iff_inter_eq_empty.mp h, card_empty] at hc
    omega
  have hbound := erdos_ko_rado hInter hSized (by omega : a ≤ n / 2)
  have hchoose := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
  rw [show n - 1 + 1 = n by omega, show a - 1 + 1 = a by omega] at hchoose
  have hn' : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC : (0 : ℚ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega : a ≤ n)
  have he : F ∩ (univ : Finset (Fin n)).powersetCard a = F := inter_eq_left.mpr hu
  rw [density, he, card_univ, Fintype.card_fin]
  apply (div_le_div_iff₀ hC hn').mpr
  exact_mod_cast calc
    F.card * n ≤ ((n - 1).choose (a - 1)) * n := Nat.mul_le_mul_right _ hbound
    _ = a * n.choose a := by rw [mul_comm, hchoose, mul_comm]

end

end FranklWangUniform
