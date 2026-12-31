module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace OneSymbol
open Module

variable {K W V ι : Type} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V]

/-- On the kernel of all lower derivatives, the next matrix derivative
lands in the original image. The step differentiates a vanishing equation.
The derivative on the coefficients of W need not be K-linear. -/
theorem derivative_mem (L : ι → W →ₗ[K] V) (d : ι → ℕ) (E : Submodule K V)
    (base : ∀ i, d i = 0 → ∀ w, L i w ∈ E)
    (step : ∀ i, 0 < d i → ∃ j, d j + 1 = d i ∧ ∃ D : W → W,
      (∀ w, L j w = 0 → L i w = -L j (D w)) ∧
      (∀ a w, L a w = 0 → (∀ b, d b = d a + 1 → L b w = 0) → L a (D w) = 0))
    (i : ι) (w : W) (hw : ∀ j, d j < d i → L j w = 0) : L i w ∈ E := by
  induction i using WellFounded.induction (measure d).wf generalizing w with
  | h i ih =>
    by_cases hi : d i = 0
    · exact base i hi w
    obtain ⟨j, hj, D, hd, hl⟩ := step i (by omega)
    rw [hd w (hw j (by omega))]
    apply E.neg_mem
    apply ih j (show d j < d i by omega)
    intro a ha
    exact hl a w (hw a (by omega)) (fun b hb => hw b (by omega))

/-- Projecting the outputs onto their local spaces preserves joint
injectivity, since the first nonzero output already belongs there. -/
theorem filtered_dimension [Fintype ι] [FiniteDimensional K V]
    (L : ι → W →ₗ[K] V) (d : ι → ℕ) (P : ι → Submodule K V)
    (sep : ∀ w, (∀ i, L i w = 0) → w = 0)
    (loc : ∀ i w, (∀ j, d j < d i → L j w = 0) → L i w ∈ P i) :
    finrank K W ≤ ∑ i, finrank K (P i) := by
  choose r hr using fun i => (P i).subtype.exists_leftInverse_of_injective (P i).ker_subtype
  let f : W →ₗ[K] (∀ i, P i) := LinearMap.pi fun i => (r i).comp (L i)
  rw [← Module.finrank_pi_fintype]
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  apply sep
  intro i
  induction i using WellFounded.induction (measure d).wf with
  | h i ih =>
    let x : P i := ⟨L i w, loc i w ih⟩
    have hx : (r i) ((P i).subtype x) = 0 := congrFun hw i
    change ((r i).comp (P i).subtype) x = 0 at hx
    rw [hr] at hx
    exact congrArg (fun y : P i => (y : V)) (show x = 0 from hx)

variable {n k : ℕ}

abbrev Coeff (K : Type) (n : ℕ) := Finset (Fin n) → K

/-- Local polynomials in E with all monomials contained in U. -/
def restricted (E : Submodule K (Coeff K n)) (U : Finset (Fin n)) :
    Submodule K (Coeff K n) where
  carrier := {f | f ∈ E ∧ ∀ S, ¬ S ⊆ U → f S = 0}
  zero_mem' := ⟨E.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨E.add_mem hf.1 hg.1, fun S h => by
    simp [hf.2 S h, hg.2 S h]⟩
  smul_mem' := fun c f hf => ⟨E.smul_mem c hf.1, fun S h => by simp [hf.2 S h]⟩

/-- U is the set of undifferentiated sites. -/
abbrev Index (n k : ℕ) := Σ U : Finset (Fin n), Fin (n - U.card) → Fin (k - 2)

def order (i : Index n k) := n - i.1.card

/-- Dimension bound from the matrix identities for the labelled derivatives. Auxiliary to the matrix approach. -/
theorem dimension_bound (F : Finset (Fin n → Fin k)) (hW : finrank K W = F.card)
    (E : Submodule K (Coeff K n)) (L : Index n k → W →ₗ[K] Coeff K n)
    (base : ∀ i, order i = 0 → ∀ w, L i w ∈ E)
    (step : ∀ i, 0 < order i → ∃ j, order j + 1 = order i ∧ ∃ D : W → W,
      (∀ w, L j w = 0 → L i w = -L j (D w)) ∧
      (∀ a w, L a w = 0 → (∀ b, order b = order a + 1 → L b w = 0) → L a (D w) = 0))
    (supp : ∀ i w S, ¬ S ⊆ i.1 → L i w S = 0)
    (sep : ∀ w, (∀ i, L i w = 0) → w = 0) :
    F.card ≤ ∑ U : Finset (Fin n), (k - 2) ^ (n - U.card) * finrank K (restricted E U) := by
  have h := filtered_dimension L order (fun i => restricted E i.1) sep
    (fun i w hw => ⟨derivative_mem L order E base step i w hw, supp i w⟩)
  rw [hW, Fintype.sum_sigma] at h
  refine h.trans_eq (Finset.sum_congr rfl ?_)
  intro U _
  change (∑ _ : Fin (n - U.card) → Fin (k - 2), finrank K (restricted E U)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

end OneSymbol
