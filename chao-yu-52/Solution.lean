module
public import GoodSets

public section
open Finset
namespace GoodSets
variable {α : Type} [Fintype α] [DecidableEq α]

theorem capacity {k : ℕ} (hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) :
    2 * (good k E H).card^2 ≤ E.card * (k * H.card^2 - ∑ x, deg H x ^ 2) :=
  capacity_proof hk E H he hh

theorem finite_bound {k : ℕ} (hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) (hn : k ≤ Fintype.card α) :
    2 * Fintype.card α * (good k E H).card^2 ≤
      k * (Fintype.card α - k) * E.card * H.card^2 :=
  finite_bound_proof hk E H he hh hn

theorem strict_bound (E H : Finset (Finset α)) (he : Uniform 2 E) (hh : Uniform 3 H)
    (hm : 0 < E.card) (hp : 0 < H.card) :
    ratio E H ≤ (3/2) * (1 - 3 / (Fintype.card α : ℝ)) ∧ ratio E H < 3/2 :=
  strict_bound_proof E H he hh hm hp

theorem extremizers (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q) :
    ∃ E H : Finset (Finset (Fin k × Fin q)), Uniform 2 E ∧ Uniform k H ∧
      0 < E.card ∧ 0 < H.card ∧
      2 * (k*q) * (good k E H).card^2 = k * (k*q - k) * E.card * H.card^2 :=
  extremizers_proof k q hk hq

theorem sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∃ E H : Finset (Finset (Fin 3 × Fin q)), Uniform 2 E ∧ Uniform 3 H ∧
      0 < E.card ∧ 0 < H.card ∧ 3/2 - ε < ratio E H :=
  sharp_proof ε hε

end GoodSets
