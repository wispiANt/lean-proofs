module

public import Alspach.BMRestBSegment0

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
theorem tok3 {p q r : ℕ}
    (h : p < 2 * n ∧ q < 2 * n ∧ r < 2 * n ∧ ¬ cg n p q ∧ ¬ cg n p r ∧ ¬ cg n q r) :
    tok n (p, q, r) := h

theorem sub3 {E : Finset (Sym2 (ZMod n))} {p q r : ℕ}
    (h1 : s(((p : ℕ) : ZMod n), ((q : ℕ) : ZMod n)) ∈ E)
    (h2 : s(((q : ℕ) : ZMod n), ((r : ℕ) : ZMod n)) ∈ E)
    (h3 : s(((r : ℕ) : ZMod n), ((p : ℕ) : ZMod n)) ∈ E) :
    s((((p, q, r) : ℕ × ℕ × ℕ).1 : ZMod n), (((p, q, r) : ℕ × ℕ × ℕ).2.1 : ZMod n)) ∈ E ∧
    s((((p, q, r) : ℕ × ℕ × ℕ).2.1 : ZMod n), (((p, q, r) : ℕ × ℕ × ℕ).2.2 : ZMod n)) ∈ E ∧
    s((((p, q, r) : ℕ × ℕ × ℕ).2.2 : ZMod n), (((p, q, r) : ℕ × ℕ × ℕ).1 : ZMod n)) ∈ E :=
  ⟨h1, h2, h3⟩

theorem qb_ok (hn : 18 ≤ n) (h6 : n % 6 = 0) : ∀ t ∈ QB n, tok n t := by
  intro t ht
  simp only [QB, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> exact tok3 (by unfold cg; omega)

theorem qb_sub (hn : 18 ≤ n) (h6 : n % 6 = 0) :
    ∀ e ∈ edgesOf (tris n (QB n)), e ∈ circulant n (Finset.Icc 1 (n / 2 - 1)) := by
  refine tris_sub (fun t ht => ?_)
  simp only [QB, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    exact sub3 (eI (s := 2) (by omega) (by omega) (by omega))
      (eI (s := 2) (by omega) (by omega) (by omega)) (eI (s := 4) (by omega) (by omega) (by omega))


end BMRest
end Alspach
