module

public import EH26.FrameSizes

@[expose] public section

/-! Strictly smaller sizes cannot change a leading sign in an
arbitrary ordered additive group. -/
noncomputable section
namespace EH26.Frame
open Lean.Grind Std
open scoped Classical
variable {G X : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]

def magnitude (x : G) := if x < 0 then -x else x
def polarity (x : G) : Option Bool := if x = 0 then none else some (if 0 < x then true else false)

def aggregate (xs : List X) (u : X → G) := xs.foldr (fun i a => u i + a) 0

theorem tiny_sum {x y z : G} (h : Tiny (magnitude x) z) (k : Tiny (magnitude y) z) :
    Tiny (magnitude (x+y)) z := by
  have cmp : magnitude (x+y) ≤ magnitude x + magnitude y := by
    unfold magnitude
    split <;> split <;> split <;> grind
  intro n
  have le := OrderedAdd.nsmul_le_nsmul (k:=n) cmp
  rw [NatModule.nsmul_add] at le
  have h' := h (n+n)
  have k' := k (n+n)
  rw [NatModule.add_nsmul] at h' k'
  grind

omit [IsLinearOrder G] [OrderedAdd G] in
theorem zero_tiny {z : G} (h : 0 < z) : Tiny (magnitude 0) z := by
  intro n
  rw [magnitude,ite_eq_right (Preorder.lt_irrefl _),NatModule.nsmul_zero]
  exact h

theorem tiny_all {z : G} (hz : 0 < z) {u : X → G} {xs : List X}
    (h : ∀ i ∈ xs, Tiny (magnitude (u i)) z) : Tiny (magnitude (aggregate xs u)) z := by
  induction xs with
  | nil => exact zero_tiny hz
  | cons a xs ih =>
    exact tiny_sum (h _ (by simp)) (ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)))

theorem leading_sign {x y : G} (h : Tiny (magnitude y) (magnitude x)) :
    polarity (x+y) = polarity x := by
  have lt := tiny_lt h
  unfold magnitude at lt
  unfold polarity
  split at lt <;> split at lt <;> split <;> split <;> grind

theorem leading_sum {u : X → G} {xs : List X} {i : X}
    (nd : xs.Nodup) (mem : i ∈ xs) (nz : u i ≠ 0)
    (h : ∀ j ∈ xs, j ≠ i → Tiny (magnitude (u j)) (magnitude (u i))) :
    polarity (aggregate xs u) = polarity (u i) := by
  have pos : 0 < magnitude (u i) := by unfold magnitude; split <;> grind
  suffices ∃ x, aggregate xs u = u i + x ∧ Tiny (magnitude x) (magnitude (u i)) by
    obtain ⟨x,eq,t⟩ := this
    rw [eq]
    exact leading_sign t
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | hi
    · subst a
      exact ⟨aggregate xs u,rfl,tiny_all pos
        (fun j hj => h _ (List.mem_cons_of_mem _ hj) (fun e => out (e ▸ hj)))⟩
    obtain ⟨x,eq,t⟩ := ih tail hi (fun j hj => h _ (List.mem_cons_of_mem _ hj))
    have lt := h a (by simp) (fun e => out (e.symm ▸ hi))
    refine ⟨u a+x,?_,tiny_sum lt t⟩
    change u a + aggregate xs u = _
    rw [eq]
    grind

end EH26.Frame
