module

public import Joined.OverlapConditional

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

def rowPairPerm {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Equiv.Perm (Finset (Fin m) × Finset (Fin m)) :=
  Equiv.prodCongr (Equiv.finsetCongr e) (Equiv.finsetCongr e)

private theorem rowPairPerm_apply {m : ℕ} (e : Equiv.Perm (Fin m))
    (z : Finset (Fin m) × Finset (Fin m)) :
    rowPairPerm e z = (z.1.map e.toEmbedding,z.2.map e.toEmbedding) := rfl

private theorem rowPairPerm_membership {m k l j : ℕ} (e : Equiv.Perm (Fin m))
    (z : Finset (Fin m) × Finset (Fin m)) :
    rowPairPerm e z ∈ overlapOrbit m k l j ↔ z ∈ overlapOrbit m k l j := by
  simp [rowPairPerm_apply, overlapOrbit, ← map_inter]

private theorem rowPairPerm_mul {m : ℕ} (e d : Equiv.Perm (Fin m))
    (z : Finset (Fin m) × Finset (Fin m)) :
    rowPairPerm (e*d) z = rowPairPerm e (rowPairPerm d z) := by
  simp only [rowPairPerm_apply, map_map]
  rfl

/-- Averaging a specified pair over ambient label permutations gives
the uniform law on its overlap orbit. This is the relabeling step in the
reduction of §2.9 to a smaller population. -/
theorem permutation_average_overlap_orbit {m k l j : ℕ}
    {z : Finset (Fin m) × Finset (Fin m)} (hz : z ∈ overlapOrbit m k l j)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    (𝔼 e : Equiv.Perm (Fin m), g (rowPairPerm e z)) =
      𝔼 z' ∈ overlapOrbit m k l j, g z' := by
  classical
  let S := overlapOrbit m k l j
  let F (Z : Finset (Fin m) × Finset (Fin m)) : ℝ :=
    𝔼 e : Equiv.Perm (Fin m), g (rowPairPerm e Z)
  have hconst (Z : Finset (Fin m) × Finset (Fin m)) (hZ : Z ∈ S) : F Z = F z := by
    obtain ⟨⟨hX,hY⟩,hxy⟩ := (mem_filter.mp hz).imp_left mem_product.mp
    obtain ⟨⟨hU,hV⟩,huv⟩ := (mem_filter.mp hZ).imp_left mem_product.mp
    obtain ⟨e,hx,hy⟩ := slice_pair_orbit
      ((mem_powersetCard.mp hX).2.trans (mem_powersetCard.mp hU).2.symm)
      ((mem_powersetCard.mp hY).2.trans (mem_powersetCard.mp hV).2.symm)
      (hxy.trans huv.symm)
    have hpair : rowPairPerm e z = Z := by simp [rowPairPerm_apply,hx,hy]
    rw [← hpair]
    unfold F
    simp_rw [← rowPairPerm_mul]
    exact (expect_equiv (s := univ) (t := univ)
      (f := fun d => g (rowPairPerm (d*e) z)) (g := fun d => g (rowPairPerm d z))
      (Equiv.mulRight e) (by simp) (fun _ _ => rfl))
  change F z = _
  calc
    _ = 𝔼 Z ∈ S, F Z := by
      rw [expect_congr rfl hconst,expect_const ⟨z,hz⟩]
    _ = 𝔼 e : Equiv.Perm (Fin m), 𝔼 Z ∈ S, g (rowPairPerm e Z) := expect_comm _ _ _
    _ = _ := by
      have he (e : Equiv.Perm (Fin m)) : (𝔼 Z ∈ S, g (rowPairPerm e Z)) =
          𝔼 Z ∈ S, g Z := expect_equiv (rowPairPerm e)
            (fun Z => (rowPairPerm_membership e Z).symm) (fun _ _ => rfl)
      simp only [he, Finset.expect_const univ_nonempty,S]

end WindowSlices
