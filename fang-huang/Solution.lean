module
public import FangHuang
public import OneEighth.Main
public import OneSixteenth.Main

public section
namespace FangHuang

theorem firstTwo : FirstPartial :=
  ⟨small_codimension 1 (Or.inl rfl), small_codimension 2 (Or.inr rfl)⟩

/-- The three densities one half, one quarter and one eighth. -/
theorem firstThree : ThreeDensities :=
  ⟨⟨small_codimension 1 (Or.inl rfl), small_codimension 2 (Or.inr rfl)⟩, atCodimension_three⟩

theorem question32 : Full := ⟨firstThree, atCodimension_four⟩

end FangHuang
