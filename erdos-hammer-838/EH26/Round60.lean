module

public import EH26.Boundary60Fixed
public import EH26.Describe60Reads
public import EH26.Symbols60
public import EH26.Syntax60Project

/-! Reading the next pass's initial type from a physical certificate.
Neither the target game nor the reconstruction needs a winning profile. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Round60
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Boundary60
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B I M : Type} (C : Cert A B) (U : Ultra I)
  [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
  (p : Input C U M) (ix : Index → Nat) (div : Divisible M)

def restored (f : Nat → B) :=
  (C.recipe.back div (Value55.template (f ∘ p.rank) p.xs (p.entries f) (p.marks f))).tests

variable {rec0 : Nat → B} {v : Nat → Tape (Scalar U)}

theorem boundary (inj : ∀ x ∈ p.xs, ∀ y ∈ p.xs, ix x = ix y → x = y)
    (out : goal C U M p ix rec0 v) :
    ∃ f : Nat → B, (∀ i, i < p.xs.length → C.l.prior (f i) = p.old i) ∧
      Boundary60.State U (.play C.s C.l) C.priorTests p.xs ix (f ∘ p.rank)
        (restored C U p div f) rec0 v := by
  obtain ⟨f,g,ok,rep,colors,typed,back,_⟩ := out
  refine ⟨f,ok,inj,colors,typed,?_⟩
  have h := reconstruct C.recipe (Linear.divisible U) div (f ∘ p.rank) p.xs g (p.entries f)
    (seen C U M p) (p.marks f) rep
  have eq := congrArg Slate.tests (back p.xs (List.Sublist.refl _))
  exact Eq.mp (congrArg (fun ms => Agree ms (restored C U p div f)) eq) h

open EH25.SweepOnline
omit [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] in
theorem coverage (x : Index) (hx : x ∈ p.xs) :
    p.rank x < p.xs.length ∧ p.loc (p.rank x) = x := by
  let loc : Fin p.xs.length → Index := fun i => p.loc i.val
  have inj : ∀ i j, loc i = loc j → i = j := by
    intro i j e
    exact Fin.ext ((p.inv _ i.isLt).symm.trans ((congrArg p.rank e).trans (p.inv _ j.isLt)))
  let ys := (List.finRange p.xs.length).map loc
  have sub : ys ⊆ p.xs := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨k,eq⟩ := p.get _ i.isLt
    change p.loc i.val ∈ p.xs
    exact eq ▸ List.get_mem p.xs ⟨p.rankPos i.val,k⟩
  have mem : x ∈ ys := by
    apply Classical.byContradiction
    intro bad
    have lt := EH26.Geo.cover (List.nodup_cons.mpr
      ⟨bad,EH26.Geo.map_nd inj rows_distinct⟩)
      (List.cons_subset.mpr ⟨hx,sub⟩)
    simp [ys] at lt
    omega
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  change p.rank (p.loc i.val) < _ ∧ p.loc (p.rank (p.loc i.val)) = p.loc i.val
  rw [p.inv _ i.isLt]
  exact ⟨i.isLt,rfl⟩

end EH26.Frame.Round60
