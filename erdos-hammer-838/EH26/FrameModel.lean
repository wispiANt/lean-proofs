module

public import EH26.FramePower
public import EH26.FrameRoots
public import EH26.TrajectoryTransfer

/-! An actual nontrivially valued real closed extension
admitting every required linear type lift. The second power extends
the first valuation coordinatewise, so it need only be convex. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Linear
open Lean.Grind Std Trajectory EH26.Sweep.Scalar.Field.Uni
variable {I : Type} (U : Ultra I)
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]

def liftValue (v : Valuation F G) : U.Power F → Extension U G :=
  Quotient.lift (s:=U.equivalent F) (fun x => Extension.pack U (fun i => v.val (x i)))
    (fun _ _ h => Extension.eq.mpr (U.mono h fun _ e => congrArg v.val e))

def valued (v : Valuation F G) : Valuation (U.Power F) (Extension U G) where
  val := liftValue U v
  mul {x y} hx hy := by
    obtain ⟨a,rfl⟩ := Ultra.rep x
    obtain ⟨b,rfl⟩ := Ultra.rep y
    have ha : U.large (fun i => a i ≠ 0) := (U.neg _).mpr fun h => hx (Ultra.pack_eq.mpr h)
    have hb : U.large (fun i => b i ≠ 0) := (U.neg _).mpr fun h => hy (Ultra.pack_eq.mpr h)
    exact Extension.eq.mpr (U.mono (U.both ha hb) fun _ e => v.mul e.1 e.2)
  mono {x y} hx le := by
    obtain ⟨a,rfl⟩ := Ultra.rep x
    obtain ⟨b,rfl⟩ := Ultra.rep y
    exact U.mono (U.both hx le) fun _ e => v.mono e.1 e.2
  twice x := by
    obtain ⟨a,rfl⟩ := Ultra.rep x
    exact Extension.eq.mpr (U.all fun _ => v.twice _)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem onto (v : Valuation F G) (all : ∀ g, ∃ x, 0 < x ∧ v.val x = g)
    (g : Extension U G) : ∃ x, 0 < x ∧ (valued U v).val x = g := by
  obtain ⟨a,rfl⟩ := Extension.rep g
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (fun i => all (a i))
  exact ⟨U.pack f,U.all fun i => (h i).1,Extension.eq.mpr (U.all fun i => (h i).2)⟩

theorem unlimited {cap : I → Nat} (tall : Tall U cap) :
    Nonzero (Natural.Group (U.Power F)) := by
  let x : U.Power F := U.pack fun i => (cap i + 1) • (1:F)
  have p := OrderedRing.zero_lt_one (R:=F)
  have q := OrderedRing.zero_lt_one (R:=U.Power F)
  have large : Tiny (1:U.Power F) x := by
    intro n
    refine U.mono (tall n) (fun i hi => ?_)
    change n • (1:F) < (cap i + 1) • (1:F)
    have le := OrderedAdd.nsmul_le_nsmul_of_le_of_le_of_nonneg
      hi (le_refl (1:F)) (Preorder.le_of_lt p)
    rw [NatModule.add_one_nsmul]
    grind
  refine ⟨Natural.val x,?_⟩
  have e : Natural.val (1:U.Power F) = 0 := (Natural.value _).one
  rw [← e]
  exact (Natural.lt_iff q (Preorder.lt_trans q (tiny_lt large))).mpr large

abbrev Scalar (U : Ultra I) := U.Power (U.Power R)
abbrev Gamma (U : Ultra I) := Extension U (Natural.Group (U.Power R))

def valuation : Valuation (Scalar U) (Gamma U) := valued U (Natural.value _)

theorem realize_value (g : Gamma U) : ∃ x, 0 < x ∧ (valuation U).val x = g :=
  onto U (Natural.value _) Natural.onto g

theorem ivt : P.IVT (Scalar U) := U.ivt (U.ivt R.ivt)

theorem divisible : Divisible (Gamma U) := Extension.divisible (Natural.divisible (U.ivt R.ivt))

theorem nonzero {cap : I → Nat} (tall : Tall U cap) : Nonzero (Gamma U) := by
  obtain ⟨x,hx⟩ := unlimited (F:=R) U tall
  exact ⟨Extension.pack U (fun _ => x),U.all fun _ => hx⟩

theorem saturated {cap : I → Nat} (tall : Tall U cap) : Saturated (Gamma U) :=
  Extension.saturated (Natural.divisible (U.ivt R.ivt)) (unlimited U tall) tall

theorem joint {cap : I → Nat} (tall : Tall U cap)
    {M : Type} [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M] (d : Divisible M)
    {xs : List (Gamma U)} {ys : List M} (same : cone xs = cone ys) (extra : List M) :
    ∃ zs : List (Gamma U), zs.length = extra.length ∧ cone (zs ++ xs) = cone (extra ++ ys) :=
  lift_tuple (divisible U) d (saturated U tall) same extra

end EH26.Frame.Linear
