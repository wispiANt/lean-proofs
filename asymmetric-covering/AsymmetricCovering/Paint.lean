module
public import AsymmetricCovering.WinLookup
public import AsymmetricCovering.UnmarkedBoth
public import AsymmetricCovering.Realization
set_option synthInstance.maxSize 4096
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Web Recode
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype K] [Fintype Iˣ] [Fintype U]

def asDraw (z : First.Draw I K) (B : Exclusions F I K U) : Draw F I K U := (z.1,z.2,B)

variable (T : Tower F I K) (W₀ W : Finset K) (z : First.Draw I K)
  (s : Hist₀ I W₀) (t : Hist₁ I U W)

def suggested (h : I) (x : Space I K) (a : Dir F I) :=
  First.marks z h (foot T.frame a x)

def chooseDir (h : I) (x : Space I K) : Dir F I :=
  if he : ∃ a, T.suggested z h x a then he.choose else (0,1)

def plain (Y : State I K U) : Color I K U :=
  match T.firstAt W₀ z s Y.1 Y.2.1 with
  | some w => (Y.1,w.val,total Y.2.2)
  | none =>
    let a := T.chooseDir z Y.1 Y.2.1
    (Y.1,height T.frame a Y.2.1,away Y.2.2 a.1)

def paint (Y : State I K U) (B : Exclusions F I K U) : Color I K U :=
  if First.reservations z Y.1 Y.2.1 then
    match T.secondAt W (asDraw z B) t Y.1 Y.2.1 Y.2.2 with
    | some w => (Y.1+w.1.val,w.2.val,total Y.2.2)
    | none => (0,0,0)
  else T.plain W₀ z s Y

def asks (Y : State I K U) : Finset (I × K) :=
  (T.secondOffers (seed W (asDraw z (fun _ => (∅ : Set (Fˣ × U))))) U
    (capSize I K)).queries t {Sum.inl ((Y.1,Y.2.2),Y.2.1)}

theorem paint_local (Y : State I K U) (B C : Exclusions F I K U)
    (ha : ∀ b ∈ T.asks W z t Y, B b = C b) :
    T.paint W₀ W z s t Y B = T.paint W₀ W z s t Y C := by
  have he : T.secondAt W (asDraw z B) t Y.1 Y.2.1 Y.2.2 =
      T.secondAt W (asDraw z C) t Y.1 Y.2.1 Y.2.2 :=
    congrArg targetOf ((T.secondOffers (seed W (asDraw z B)) U (capSize I K)).simultaneous t
      {Sum.inl ((Y.1,Y.2.2),Y.2.1)} B C ha _ (mem_singleton_self _))
  simp only [paint,he]

def keeps (Y : State I K U) (B : Exclusions F I K U) (j : I) :=
  if First.reservations z Y.1 Y.2.1 then
    T.secondAt W (asDraw z B) t Y.1 Y.2.1 Y.2.2 ≠ none
  else
    T.firstAt W₀ z s Y.1 Y.2.1 ≠ none ∨
      (∃ a, T.suggested z Y.1 Y.2.1 a) ∧
      ∀ a, T.suggested z Y.1 Y.2.1 a → a.1 ≠ j ∧ height T.frame a Y.2.1 ∈ W

def address (e : Action F I K U) : I × K :=
  (e.1.1,e.2.1 / T.up (T.scale e.1.2))

def lookup (B : Exclusions F I K U) : Tables F I K U where
  marked := First.marks z
  permit e := (e.1.2,e.2.2) ∉ B (T.address e)
  exclude e := (e.1.2,e.2.2) ∈ B (T.address e)
  apart _ h := h
  firstWin := T.firstLookup W₀ z s
  secondWin := T.secondLookup W (asDraw z B) t

theorem paint_record (hs : W₀ ⊆ W) (B : Exclusions F I K U)
    (X : State I K U) (e : Action F I K U)
    (hp : (e.1.2,e.2.2) ∉ B (T.address e))
    (hk : T.keeps W₀ W z s t (X + T.delta e) B e.1.1) :
    let R := T.lookup W₀ W z s t B
    let out := T.paint W₀ W z s t (X + T.delta e) B
    out.2.1 ∈ W ∧ (T.original R X.1 X.2.1 X.2.2 e out ∨
      ∃ a, T.other R X.1 X.2.1 X.2.2 e out a) := by
  let Y := X + T.delta e
  let h := Y.1
  let x := Y.2.1
  let c := Y.2.2
  change T.keeps W₀ W z s t Y B e.1.1 at hk
  dsimp only
  change (T.paint W₀ W z s t Y B).2.1 ∈ W ∧ _
  by_cases hr : First.reservations z Y.1 Y.2.1
  · simp only [keeps,hr,ite_true] at hk
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hk
    have he : T.paint W₀ W z s t Y B = (h+w.1.val,w.2.val,total c) := by
      simp only [paint,hr,ite_true,hw]; rfl
    simp only [show X + T.delta e = Y from rfl,he]
    obtain ⟨hl,ht⟩ := T.second_won W (asDraw z B) t hw
    refine ⟨w.2.property,Or.inr ⟨e.1,Or.inr ⟨rfl,w.1.val,w.1.ne_zero,rfl,rfl,
      (ht e.1).1,?_,(hl e.1).symm⟩⟩⟩
    have hb : (e.1.2,c e.1.1) ∈ B (T.testBlock w.1.val x w.2.val e.1) := (ht e.1).2
    have ha : T.address (T.mate w.1.val e.1,offset T.frame e.1 (T.mate w.1.val e.1) x w.2.val,
        c e.1.1) = T.testBlock w.1.val x w.2.val e.1 :=
      Prod.ext rfl (T.owner w.1.ne_zero x w.2.val e.1).symm
    rw [← ha] at hb
    exact hb
  · simp only [keeps,hr,ite_false] at hk
    cases hw : T.firstAt W₀ z s Y.1 Y.2.1 with
    | some w =>
      have he : T.paint W₀ W z s t Y B = (h,w.val,total c) := by
        simp only [paint,hr,ite_false,plain,hw]; rfl
      simp only [show X + T.delta e = Y from rfl,he]
      obtain ⟨hl,ht⟩ := T.first_won W₀ z s hw
      exact ⟨hs w.property,Or.inl ⟨rfl,rfl,(hl e.1).symm,fun b hne => ht e.1 b hne.symm⟩⟩
    | none =>
      obtain ⟨hex,hgood⟩ := hk.resolve_left (not_not.mpr hw)
      let a := T.chooseDir z h x
      have ha : T.suggested z h x a := by
        unfold a chooseDir
        rw [dite_eq_left hex]
        exact hex.choose_spec
      have he : T.paint W₀ W z s t Y B = (h,height T.frame a x,away c a.1) := by
        simp only [paint,hr,ite_false,plain,hw]; rfl
      simp only [show X + T.delta e = Y from rfl,he]
      exact ⟨(hgood a ha).2,Or.inr ⟨a,Or.inl ⟨(hgood a ha).1,hp,rfl,rfl,rfl,ha⟩⟩⟩

end
end AsymmetricCovering.Geometry.Tower
