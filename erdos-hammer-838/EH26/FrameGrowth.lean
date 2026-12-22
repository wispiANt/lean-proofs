module

public import EH26.FrameMatrix
public import EH26.FrameNatural

/-! Growth by every integer factor implies strict growth in the
natural group. It suffices to check consecutive coordinates. -/

@[expose] public section
namespace EH26.Frame.Natural
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
variable {I : Type} [LT I] {d : Nat}

theorem larger {x y z w : F} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tiny (x*y) (z*w) ↔ val x - val z < val w - val y := by
  rw [← lt_iff (OrderedRing.mul_pos hx hy) (OrderedRing.mul_pos hz hw),
    pos_mul hx hy,pos_mul hz hw]
  grind

theorem chain {G : Type} [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    (a : Fin d → G)
    (h : ∀ i j : Fin d, i.val+1 = j.val → a i < a j) (r s : Fin d) (lt : r < s) :
    a r < a s := by
  obtain ⟨n,ne⟩ := s
  induction n with
  | zero => have : r.val < 0 := lt; omega
  | succ n ih =>
    have rn : r.val < n+1 := lt
    by_cases e : r.val = n
    · exact h _ _ (congrArg Nat.succ e)
    · have ln : r < (⟨n,by omega⟩ : Fin d) := show r.val < n by omega
      exact Preorder.lt_trans (ih (by omega) ln) (h _ _ rfl)

theorem frame_growth (u : I → Col F d) (pos : ∀ x r, 0 < u x r)
    (adj : ∀ x y, x < y → ∀ r s : Fin d, r.val+1 = s.val →
      Tiny (u y r * u x s) (u x r * u y s)) :
    Growth (fun i => values (value F) (u i)) := by
  intro x y xy
  exact chain (fun i => val (u y i) - val (u x i)) (fun r s rs =>
    (larger (pos y r) (pos x s) (pos x r) (pos y s)).mp (adj x y xy r s rs))

end EH26.Frame.Natural
