module
public import AsymmetricCovering.Winners
public import AsymmetricCovering.BoardMatching
public import AsymmetricCovering.UnmarkedMatching
public import AsymmetricCovering.Recovery
set_option synthInstance.maxSize 4096

/-! The two line lookup tables used in the record argument. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Web
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype K] [Fintype Iˣ] [Fintype U]

abbrev Hist₀ (I : Type) [Fintype I] [DecidableEq I] {K : Type} [Fintype K] (W : Finset K) :=
  List (Edge (First.Pt I K) W (pad (First.Pt I K) W (Fintype.card K)))

abbrev Hist₁ (I U : Type) [Field I] [Fintype I] [Fintype Iˣ] [DecidableEq I] [Fintype U]
    {K : Type} [Fintype K] (W : Finset K) :=
  List (Edge (Point I K U) (Choice I W)
    (pad (Point I K U) (Choice I W) (capSize I K)))

variable (T : Tower F I K) (W : Finset K)
variable (z : First.Draw I K) (s : Hist₀ I W)
def firstAt (h : I) (x : Space I K) :=
  targetOf ((First.offers T.frame W z).run (fun _ => ()) s (.inl (h,x)))

def firstLookup (h : I) (a : Dir F I) (l : Space I K) (w : K) : Space I K :=
  if hw : w ∈ W then
    (ownerOf (h,l) ((First.offers T.frame W z).run (fun _ => ()) s
      (.inr (⟨w,hw⟩,a,h,l)))).2
  else 0

omit [Fintype Iˣ] in
theorem first_won {h : I} {x : Space I K} {w : W} (he : T.firstAt W z s h x = some w) :
    (∀ a, T.firstLookup W z s h a (foot T.frame a x) w = x) ∧
    ∀ a b : Dir F I, a.1 ≠ b.1 → ¬First.marks z h (mark T.frame a b x w) := by
  obtain ⟨hel,ho⟩ := Web.won (lineWeb T.frame I) (First.offers T.frame W z)
    (fun _ => ()) s rfl (h,x) w he
  have hm := (first_eligibility T.frame (First.reservations z) (First.marks z)
    (fun w : W => w.val) h x w).mp hel.2
  refine ⟨fun a => ?_,hm.2⟩
  rw [firstLookup,dite_eq_left w.property]
  exact congrArg Prod.snd (ho a (h,foot T.frame a x))

variable (d : Draw F I K U) (t : Hist₁ I U W)
def secondAt (h : I) (x : Space I K) (c : I → U) :=
  targetOf ((T.secondOffers (seed W d) U (capSize I K)).run d.2.2 t (.inl ((h,c),x)))

def secondLookup (h : I) (c : I → U) (a : Dir F I) (l : Space I K)
    (κ : I) (w : K) : Space I K :=
  if hk : κ ≠ 0 then if hw : w ∈ W then
    (ownerOf ((h,c),l) ((T.secondOffers (seed W d) U (capSize I K)).run d.2.2 t
      (.inr ((Units.mk0 κ hk,⟨w,hw⟩),a,(h,c),l)))).2
    else 0
  else 0

theorem second_won {h : I} {x : Space I K} {c : I → U} {w : Choice I W}
    (he : T.secondAt W d t h x c = some w) :
    (∀ a, T.secondLookup W d t h c a (foot T.frame a x) w.1 w.2 = x) ∧
    ∀ a, T.test (seed W d) d.2.2 ((h,c),x) w a := by
  obtain ⟨hel,ho⟩ := Web.won (T.secondWeb U) (T.secondOffers (seed W d) U (capSize I K))
    d.2.2 t rfl ((h,c),x) w he
  have hm := (T.eligibility (seed W d) d.2.2 ((h,c),x) w).mp hel.2
  refine ⟨fun a => ?_,hm.2⟩
  rw [secondLookup,dite_eq_left w.1.ne_zero,dite_eq_left w.2.property]
  rw [show Units.mk0 (w.1 : I) w.1.ne_zero = w.1 from Units.ext rfl]
  exact congrArg Prod.snd (ho a ((h,c),foot T.frame a x))

end
end AsymmetricCovering.Geometry.Tower
