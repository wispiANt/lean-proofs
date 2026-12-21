module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


/- A signed-cube analogue of the map-to-permutation sum in Tau Ceti's
LinearAlgebra/Multilinear/Polarization.lean. The rectangular case needs
cancellation even when a row chose a column outside the selected minor. -/
namespace TreePilot
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

noncomputable def val (s : V → ℤˣ) (j : V) : ℝ := ((s j : ℤ) : ℝ)

def flip (v : V) : Equiv.Perm (V → ℤˣ) where
  toFun s := Function.update s v (-s v)
  invFun s := Function.update s v (-s v)
  left_inv s := by simp
  right_inv s := by simp

private lemma cancel (B : Matrix I V ℝ) (e : I ↪ V) (f : I → V) (i : I)
    (hi : ∀ j, f j ≠ e i) :
    ∑ s : V → ℤˣ, (∏ j, val s (e j)) * (∏ j, val s (f j) * B j (f j)) = 0 := by
  let F := fun s : V → ℤˣ => (∏ j, val s (e j)) * (∏ j, val s (f j) * B j (f j))
  have changeSign (s) : F (flip (e i) s) = - F s := by
    have hv (v : V) (h : v ≠ e i) : val (flip (e i) s) v = val s v := by
      simp [val, flip, Function.update_of_ne h]
    have h₁ : (∏ j, val (flip (e i) s) (e j)) = - ∏ j, val s (e j) := by
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => val s (e j)) (mem_univ i),
        ← neg_mul]
      congr 1
      · simp [val, flip]
      · exact prod_congr rfl fun j hj => hv _ (e.injective.ne (mem_erase.mp hj).1)
    unfold F
    rw [h₁, neg_mul]
    congr 2
    exact prod_congr rfl fun j _ => by rw [hv _ (hi j)]
  have h := Equiv.sum_comp (flip (e i)) F
  simp only [changeSign, sum_neg_distrib] at h
  change ∑ s, F s = 0
  linarith

theorem sign_of_minor (B : Matrix I V ℝ) (e : I ↪ V)
    (hp : (B.submatrix id e).permanent ≠ 0) :
    ∃ s : V → ℤˣ, ∀ i, (∑ v, val s v * B i v) ≠ 0 := by
  classical
  let F := fun (f : I → V) (s : V → ℤˣ) =>
    (∏ j, val s (e j)) * (∏ j, val s (f j) * B j (f j))
  let good := univ.filter (fun f : I → V => ∀ i, ∃ j, f j = e i)
  have eq : (∑ f ∈ good, ∑ s, F f s) = ∑ f : I → V, ∑ s, F f s := by
    refine sum_subset (filter_subset _ _) ?_
    intro f _ hf
    simp only [good, mem_filter, mem_univ, true_and, not_forall, not_exists] at hf
    obtain ⟨i, hi⟩ := hf
    exact cancel B e f i hi
  have reduce : (∑ f ∈ good, ∑ s, F f s) =
      ∑ σ : Equiv.Perm I, ∑ s : V → ℤˣ, ∏ i, B (σ i) (e i) := by
    symm
    refine sum_bij (fun (σ : Equiv.Perm I) _ j => e (σ.symm j)) ?_ ?_ ?_ ?_
    · intro σ _
      exact mem_filter.mpr ⟨mem_univ _, fun i => ⟨σ i, by simp⟩⟩
    · intro σ _ τ _ h
      have hsym : σ.symm = τ.symm := Equiv.ext fun i => e.injective (congrFun h i)
      simpa using congrArg Equiv.symm hsym
    · intro f hf
      choose g hg using (mem_filter.mp hf).2
      have inj : Function.Injective g := fun i j h => e.injective (by rw [← hg, ← hg, h])
      let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
      refine ⟨σ, mem_univ _, funext fun j => ?_⟩
      have h : f (σ (σ.symm j)) = e (σ.symm j) := hg _
      simpa using h.symm
    · intro σ _
      refine sum_congr rfl fun s _ => ?_
      unfold F
      rw [← Equiv.prod_comp σ (fun j => val s (e (σ.symm j)) * B j (e (σ.symm j))),
        ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [Equiv.symm_apply_apply, ← mul_assoc]
      rcases Int.units_eq_one_or (s (e i)) with h | h <;> simp [val, h]
  by_contra! bad
  have zero : (∑ f : I → V, ∑ s, F f s) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    obtain ⟨i, hi⟩ := bad s
    unfold F
    rw [← mul_sum, ← Fintype.prod_sum (fun i v => val s v * B i v),
      prod_eq_zero (f := fun j => ∑ v, val s v * B j v) (mem_univ i) hi, mul_zero]
  rw [← eq, reduce, sum_comm] at zero
  change (∑ _s : V → ℤˣ, (B.submatrix id e).permanent) = 0 at zero
  simp [hp] at zero

end TreePilot
