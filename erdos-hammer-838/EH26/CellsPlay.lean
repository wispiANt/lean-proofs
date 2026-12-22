module

public import EH26.CellsTerminal

/-! Transfer the existing seven-clause geometric compiler to open
predicates on move archives and coded terminal data. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar Sweep.Scalar.Field.Uni Geo.Words.Game Geo.Words.Game.Marker
open Geo.Words.Game.Render
open scoped Classical

structure Tower where
  member : Nat → Data → Data → Prop
  total : ∀ s z, ∃ d, member s z d
  regular : ∀ s, Regular (member s)

def Tower.system (T : Tower) (G : Nat) : System Data :=
  ⟨G,T.member,T.total,fun d => pt (pin d),bands G,bands_apart G⟩

abbrev Domain := Canvas ⊗ᵣ Pixels

def stage (i : Nat) (u : Data → Data) (x : Moves × Data) :=
  inputs x.1 (pin x.2) (gap (u x.2) i)

theorem stage_alg {u : Data → Data} (h : PolyMap Pixels Pixels u)
    (i l j k : Nat) : Alg Domain (fun x => value (stage i u x l j k)) := by
  cases l with
  | succ l => exact .coord (Join.fst (Canvas.read l j k))
  | zero =>
    have a (n) : Alg Domain (fun x => value (present (x.2 0 0 n))) :=
      (Alg.coord (Join.snd (Pixels.atIndex 0 0 n))).congr (fun _ => (value_present _).symm)
    have b (n) : Alg Domain (fun x => value (present (u x.2 1 i n))) :=
      ((h _ (Pixels.atIndex 1 i n)).pull PolyMap.snd).congr (fun _ => (value_present _).symm)
    cases j <;> cases k
    · exact a 0
    · exact a 1
    · exact b 0
    · exact b 1

theorem stage_sa (G i : Nat) (p : Form) (h : Field.Free p.compile) :
    SA Domain (fun x => p.eval (stage i (chooseData G) x)) := by
  have first := form_sa (ρ:=stage i (fun d => d)) (stage_alg PolyMap.id i) p h
  have second := form_sa (ρ:=stage i (fun _ => standard))
    (stage_alg (u:=fun _ => standard) (fun _ _ => .const _) i) p h
  have good : SA Domain (fun x => Valid G x.2) := (valid_sa G).pull PolyMap.snd
  apply (good.ite first second).congr
  intro x
  unfold stage chooseData
  split <;> simp_all only

theorem legal_sa (T : Tower) (G : Nat) {C : Calendar} {a : Copy} {k y : Nat}
    (v : a.Valid C (T.system G) k) (hy : a.leaves y) :
    SA Domain (fun x => LegalPlay a.code a.tree y x.1 ((T.system G).point x.2)
      ((T.system G).band x.2 a.group)) := by
  apply (stage_sa G a.group (localTest C.stop a.code a.tree y offers (row 0) (row 1))
    (local_free ..)).congr
  intro x
  let e := stage a.group (chooseData G) x
  have ep : atXY e (row 1) = endpoints (bands G x.2 a.group) :=
    (gap_band v.1 x.2).symm
  exact local_iff e C.stop a.code a.tree y offers _ _ _ ep hy
    (fun t ht => (v.2.finite t y hy ht).1)

end EH26.Cells
