module

public import Joined.InteriorBlockLaw
public import Joined.ProductDecomposition

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowSlices

abbrev BlockRows (m k b : ℕ) (hb : 0 < b) :=
  ∀ i : Fin b, (balancedBlock m b hb i).powersetCard (balancedPart k b i)

noncomputable def assembleBlockRow {m k b : ℕ} {hb : 0 < b}
    (X : BlockRows m k b hb) : fullSlice m k :=
  ⟨univ.biUnion (fun i => (X i).val),
    mem_powersetCard.mpr ⟨subset_univ _,balanced_rows_card hb X⟩⟩

/-- Restrict an ambient product-slice score to the rows compatible with a
fixed balanced layout in its two parts. -/
noncomputable def productBlockRestriction {m k n l b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    productSliceSpace m k n l →ₗ[ℝ]
      EuclideanSpace ℝ (BlockRows m k b hb × BlockRows n l d hd) where
  toFun f := WithLp.toLp 2 fun X => f (assembleBlockRow X.1,assembleBlockRow X.2)
  map_add' f g := rfl
  map_smul' a f := rfl

end WindowSlices
