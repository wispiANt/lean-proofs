module
public import OneSixteenth.General

@[expose] public section


/-! The local region at density one sixteenth. A family is off the local region when it contains
less than `15/16` of every codimension-four subcube. Families
on the local region are the `Near` alternative, with outside fraction `η ≤ 1/16`. -/
namespace FangHuang
open Finset

/-- `F` contains less than `15/16` of every codimension-four subcube `{x | ∀ i ∈ Q, x i = c i}`. -/
def OffLocal {n : ℕ} (F : Finset (Vertex n)) : Prop :=
  ∀ (Q : Finset (Fin n)) (c : Fin n → Bool), Q.card = 4 →
    16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card < 15 * 2 ^ (n - 4)

end FangHuang
