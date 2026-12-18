module
public import Loom.Geometry
import Loom.Vendor.EulerConjecture
public section
namespace Loom
theorem order_six : ¬ Sharp 6 := by
  intro h
  obtain ⟨L,K,hl,hk,hb⟩ := orthogonal_of_sharp (by decide) h
  exact LatinSquare.not_exists_orthogonal_fin_six
    ⟨⟨L,hl.1,hl.2⟩,⟨K,hk.1,hk.2⟩,hb⟩
end Loom
