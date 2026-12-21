module

public import BM.Dominance

@[expose] public section

/-! Graph closure for exterior coordinates, adapting Trajectory.Graph.mul. -/
namespace EH26.Trajectory.Graph
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Lean.Grind
variable {X F I : Type} [Lean.Grind.Field F] [LT F]
  {e : X → Env F} {f g : X → F}

theorem add (h : Graph e f) (k : Graph e g) : Graph e (fun x => f x + g x) := by
  let z : X × F → F := Prod.snd
  let u : X × F → F := fun p => f p.1
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  have b := ((k.pull (Prod.fst (β:=F))).weaken z).weaken u
  obtain ⟨r,w⟩ := b.query (.equal (var 2) (.add (var 1) (var 0)))
  obtain ⟨t,m⟩ := a.query r
  refine ⟨t,fun x y => ?_⟩
  have eq := (m (x,y)).trans (w (x,y))
  simp only [Sentence.holds,var,Term.eval,z,u,adj,extend,ops] at eq
  exact eq

theorem sub (h : Graph e f) (k : Graph e g) : Graph e (fun x => f x - g x) := by
  let z : X × F → F := Prod.snd
  let u : X × F → F := fun p => f p.1
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  have b := ((k.pull (Prod.fst (β:=F))).weaken z).weaken u
  obtain ⟨r,w⟩ := b.query (.equal (.add (var 2) (var 0)) (var 1))
  obtain ⟨t,m⟩ := a.query r
  refine ⟨t,fun x y => ?_⟩
  have eq := (m (x,y)).trans (w (x,y))
  simp only [Sentence.holds,var,Term.eval,z,u,adj,extend,ops] at eq
  exact eq.trans (show y + g x = f x ↔ y = f x - g x by grind)

theorem div (h : Graph e f) (k : Graph e g) (nz : ∀ x, g x ≠ 0) : Graph e (fun x => f x / g x) := by
  let z : X × F → F := Prod.snd
  let u : X × F → F := fun p => f p.1
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  have b := ((k.pull (Prod.fst (β:=F))).weaken z).weaken u
  obtain ⟨r,w⟩ := b.query (.equal (.mul (var 2) (var 0)) (var 1))
  obtain ⟨t,m⟩ := a.query r
  refine ⟨t,fun x y => ?_⟩
  have eq := (m (x,y)).trans (w (x,y))
  simp only [Sentence.holds,var,Term.eval,z,u,adj,extend,ops] at eq
  exact eq.trans (show y * g x = f x ↔ y = f x / g x by have := nz x; grind)

theorem zero (e : X → Env F) : Graph e (fun _ => (0:F)) := by
  simpa only [Term.eval,ops,Lean.Grind.Ring.intCast_zero] using term e (.int 0)

theorem one (e : X → Env F) : Graph e (fun _ => (1:F)) := by
  simpa only [Term.eval,ops,Lean.Grind.Ring.intCast_one] using term e (.int 1)

theorem sum {A : Type} (xs : List A) (a : X → A → F)
    (h : ∀ i, Graph e (fun x => a x i)) : Graph e (fun x => Frame.total xs (a x)) := by
  induction xs with
  | nil => exact zero e
  | cons i xs ih => exact (h i).add ih

theorem product {A : Type} (xs : List A) (a : X → A → F)
    (h : ∀ i, Graph e (fun x => a x i)) : Graph e (fun x => BM.Lift.prod xs (a x)) := by
  induction xs with
  | nil => exact one e
  | cons i xs ih => exact (h i).mul ih

theorem column {d : Nat} (v : I → Tape F) (xs : X → List I) (i : X → I) (l : Nat)
    (h : ∀ x, (xs x)[l]? = some (i x)) (ws : List (BM.Lift.Word d)) (j : Fin (ws.length+1)) :
    Graph (fun x => Trajectory.read ((xs x).map v))
      (fun x => BM.Lift.column ws (fun z => v (i x) 0 z.val) j) := by
  apply product (BM.Lift.entry ws j) (fun x z => v (i x) 0 z.val)
  intro z
  simpa only [Term.eval,Trajectory.read,List.getElem?_map,h,Option.map_some] using
    term (fun x => Trajectory.read ((xs x).map v)) (.var 0 l z.val)

theorem coefficient {k d r : Nat} (ws : List (BM.Lift.Word d)) (p : BM.Poly k d)
    (C : Fin r → Frame.Col F (ws.length+1))
    (h : ∀ i j, Graph e (fun _ => C i j)) (a : BM.Lift.KeyAt k r) :
    Graph e (fun _ => BM.Lift.coeff ws p C a) := by
  apply sum (BM.Lift.expand p) (fun _ b => BM.Lift.summand ws b (fun i => C (a i)))
  intro b
  exact (term e (.int b.1)).mul (product (List.finRange k)
    (fun _ i => C (a i) (BM.Lift.slot (b.2 i) ws)) (fun i => h _ _))
end EH26.Trajectory.Graph
