module
public import FangHuang

public section
namespace FangHuang

theorem firstTwo : FirstPartial :=
  ⟨small_codimension 1 (Or.inl rfl), small_codimension 2 (Or.inr rfl)⟩

end FangHuang
