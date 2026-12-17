module
public import FiskMinors.Pair
public import FiskMinors.Slice
public import FiskMinors.Signs
public section
open Polynomial
namespace Fisk

theorem Tests.diag {u : ℕ → ℝ} (ht : Tests u) : Diag u :=
  fun N _ => ht.moment_diag N

theorem Tests.pairs {w : ℕ → ℝ} (hw : w 0 = 1) (ht : Tests (delta w)) : Pairs w :=
  fun _ _ hf hg hp hn =>
    (ht.diag.pair hw hf.nonpos (hf.deletions hg hp) hn).2.2.2 (hf.1 0 (Nat.zero_le _))

theorem D_prop {f g : P} (h : PropTo f g) : D f g = 0 := by
  rw [← Dw_single]
  exact prop_zero _ h

theorem D_result {f g : P} (hf : f.IsNonposRealRooted) (hd : Deletions f g)
    (hn : ¬ PropTo f g) :
    (D f g).natDegree + 1 = f.natDegree ∧ (D f g).IsNonposRealRooted ∧
    Away (D f g) ∧ (0 < f.coeff 0 → Good (D f g)) := by
  obtain ⟨h1,h2,h3,h4⟩ := diag_adj.pair rfl hf hd hn
  rw [← Dw_single]
  exact ⟨h1,h2,h3.away,h4⟩

theorem D_zero {f g : P} (hf : f.IsNonposRealRooted) (hd : Deletions f g) :
    D f g = 0 ↔ PropTo f g := by
  refine ⟨fun he => ?_, D_prop⟩
  by_contra hn
  have := (D_result hf hd hn).2.1.1.2
  simp [he] at this

theorem D_left_zero (g : P) : D 0 g = 0 := by simp [D,series]
end Fisk
