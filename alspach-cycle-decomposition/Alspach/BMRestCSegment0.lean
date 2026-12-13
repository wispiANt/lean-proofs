module

public import Alspach.BMRestB

@[expose] public section

/-! BM `h = 1` rest: gadget B, the cover of differences 2 and 4. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
theorem cv_H {a x s : ℕ} (i : ℕ) (hi : i < n) (hi1 : i + 1 < n)
    (h : cg n (vB n i) x ∧ cg n (vB n (i + 1)) (x + s) ∨
      cg n (vB n i) (x + s) ∧ cg n (vB n (i + 1)) x) :
    s(((x : ℕ) : ZMod n), ((x + s : ℕ) : ZMod n)) ∈ edgesOf (u1 n a :: u2 n a :: (tris n (QB n) ++ [BM31.hl n (vB n)])) := by
  refine gl_mem (Or.inr (Or.inr (Or.inl rfl))) (hl_edge' (i := i) hi ?_)
  rwa [succ_mod_eq hi, if_neg (show ¬ (i + 1 = n) by omega)]

theorem cv_Q1 {a x s : ℕ} (q : ℕ) (hq : q < n / 6)
    (h : cg n x (6 * q + 1) ∧ cg n (x + s) (6 * q + 3) ∨
      cg n x (6 * q + 3) ∧ cg n (x + s) (6 * q + 5) ∨
      cg n x (6 * q + 1) ∧ cg n (x + s) (6 * q + 5)) :
    s(((x : ℕ) : ZMod n), ((x + s : ℕ) : ZMod n)) ∈ edgesOf (u1 n a :: u2 n a :: (tris n (QB n) ++ [BM31.hl n (vB n)])) :=
  gl_mem (Or.inr (Or.inr (Or.inr (tri_in (qb1 hq))))) (tri_edge (by tauto))

theorem cv_Q2 {a x s : ℕ} (q : ℕ) (hq : q < n / 6)
    (h : cg n x (6 * q + 2) ∧ cg n (x + s) (6 * q + 4) ∨
      cg n x (6 * q + 4) ∧ cg n (x + s) (6 * q + 6) ∨
      cg n x (6 * q + 2) ∧ cg n (x + s) (6 * q + 6)) :
    s(((x : ℕ) : ZMod n), ((x + s : ℕ) : ZMod n)) ∈ edgesOf (u1 n a :: u2 n a :: (tris n (QB n) ++ [BM31.hl n (vB n)])) :=
  gl_mem (Or.inr (Or.inr (Or.inr (tri_in (qb2 hq))))) (tri_edge (by tauto))


end BMRest
end Alspach
