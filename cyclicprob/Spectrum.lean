module
public import Spectrum.Local
public import Spectrum.Core
public import Spectrum.Examples
public import Spectrum.Top
public import Spectrum.Lower

@[expose] public section
namespace Spectrum
open Ordinal

theorem index_bound (G : Type) [Group G] [Fintype G] :
    ∃ g : G, (∀ x : G, orderOf x ≤ orderOf g) ∧
      let m := (Subgroup.zpowers g).index
      Fractions (m.factorial ^ 2) (probability G) ∧
      4 * (m : ℚ) * probability G ^ 2 ≤ 9 :=
  cyclic_index localBound G

theorem rational_closure : closure values ⊆ Set.range (fun q : ℚ => (q : ℝ)) :=
  rationalClosure (budget localBound) positive

instance decreasing : IsWellOrder values (· > ·) := wellOrder (budget localBound) positive

theorem order_type : type (α := values) (· > ·) = ω ^ ω :=
  le_antisymm (upper (budget localBound) positive) (lower rich)

theorem abelian_subset : abelian 1 ⊆ values := by
  rintro _ ⟨G,g,f,_,rfl⟩
  exact ⟨G,inferInstance,f,rfl⟩

instance decreasingAbelian : IsWellOrder (abelian 1) (· > ·) :=
  { wf := InvImage.wf (Set.embeddingOfSubset _ _ abelian_subset) decreasing.wf }

theorem abelian_order_type : type (α := abelian 1) (· > ·) = ω ^ ω := by
  refine le_antisymm (le_trans ?_ order_type.le) (lower fun k => rich_abelian k 1 one_pos)
  exact type_le_iff'.mpr ⟨⟨Set.embeddingOfSubset _ _ abelian_subset, Iff.rfl⟩⟩

end Spectrum
