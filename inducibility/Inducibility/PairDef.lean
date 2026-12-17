module

public import Inducibility.Recurrence
public import Inducibility.Triple

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α)

def pairTerm (n : ℕ) (v : α) : Coeff :=
  ∑ a, ∑ b, (M.w a * M.w b * M.A v a * M.A v b) •
    ∑ x : Fin n → α, M.mass x • timesW (timesW
      (Z (M.pairs (Fin.cons a (Fin.cons b x) : Fin (n+2) → α)).card))

end Inducibility.Model
