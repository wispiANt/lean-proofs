module

public import EH26.CellsPlay

/-! Semialgebraicity of the actual recursive marker predicates, with
existence of an entire simultaneous offer before any child is chosen. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker
open scoped Classical

theorem patch_map (C : Calendar) (s : Nat) :
    PolyMap (Domain ⊗ᵣ Canvas) Canvas (fun x => patch C s x.1.1 x.2) := by
  rintro _ ⟨t,i,j⟩
  by_cases e : C.slot t = s
  · simp only [patch,e,if_true]
    exact .coord (Join.snd (Canvas.read t i j))
  · simp only [patch,e,if_false]
    exact .coord (Join.fst (Join.fst (Canvas.read t i j)))

variable {X : Type} {B : Basis X}

theorem SA.leaves {L : Leaves} {n : Nat} (b : ∀ x, L x → x ≤ n) {p : Nat → X → Prop}
    (h : ∀ i, L i → SA B (p i)) : SA B (fun x => ∀ i, L i → p i x) := by
  have t : ∀ i < n+1, SA B (fun x => L i → p i x) := by
    intro i _
    by_cases e : L i
    · exact (SA.fixed (L i)).imp (h i e)
    · exact (SA.fixed True).congr (by intro x; simp [e])
  exact (SA.range _ (p:=fun i x => L i → p i x) t).congr
    (fun x => ⟨fun k i e => k i (Nat.lt_succ_of_le (b i e)) e,fun k i _ => k i⟩)

variable {T : Tower} {G k : Nat} {C : Calendar} {a : Copy}

theorem q_sa (v : a.Valid C (T.system G) k)
    (f s : Nat) (L : Leaves) (b : ∀ x, L x → a.leaves x) :
    SA Domain (fun x => Q C (T.system G) a f s L x.1 x.2) := by
  induction f generalizing s L with
  | zero =>
    exact SA.leaves (n:=a.code.last) (L:=L) b
      (p:=fun i (x : Moves × Data) => LegalPlay a.code a.tree i x.1 ((T.system G).point x.2)
        ((T.system G).band x.2 a.group)) (fun _ hi => legal_sa _ _ v (b _ hi))
  | succ f ih =>
    have active : SA (Domain ⊗ᵣ Canvas) (fun x => ∀ i, L i →
        ∃ e, T.member s x.1.2 e ∧ Q C (T.system G) a f (s+1)
          (a.child C s L (a.read C s i)) (patch C s x.1.1 x.2) e) := by
      have child (i : Nat) : SA (Domain ⊗ᵣ Canvas) (fun x => ∃ e, T.member s x.1.2 e ∧
          Q C (T.system G) a f (s+1) (a.child C s L (a.read C s i))
            (patch C s x.1.1 x.2) e) := by
        have test := ih (s+1) (a.child C s L (a.read C s i)) (fun y h => b y h.1)
        have rel : PolyMap ((Domain ⊗ᵣ Canvas) ⊗ᵣ Pixels) (Pixels ⊗ᵣ Pixels)
            (fun x => (x.1.1.2,x.2)) :=
          ((PolyMap.snd.comp PolyMap.fst).comp PolyMap.fst).pair PolyMap.snd
        have move : PolyMap ((Domain ⊗ᵣ Canvas) ⊗ᵣ Pixels) Domain
            (fun x => (patch C s x.1.1.1 x.1.2,x.2)) :=
          ((patch_map C s).comp PolyMap.fst).pair PolyMap.snd
        exact (((T.regular s).pull rel).both (test.pull move)).existsOver pixels_full
      exact SA.leaves (n:=a.code.last) (L:=L) b (p:=fun i (x : (Moves × Data) × Moves) => ∃ e, T.member s x.1.2 e ∧
        Q C (T.system G) a f (s+1) (a.child C s L (a.read C s i))
          (patch C s x.1.1 x.2) e) (fun i _ => child i)
    have passive : SA Domain (fun x => ∀ e, T.member s x.2 e →
        Q C (T.system G) a f (s+1) L x.1 e) := by
      have rel : PolyMap (Domain ⊗ᵣ Pixels) (Pixels ⊗ᵣ Pixels) (fun x => (x.1.2,x.2)) :=
        (PolyMap.snd.comp PolyMap.fst).pair PolyMap.snd
      have prev : PolyMap (Domain ⊗ᵣ Pixels) Domain (fun x => (x.1.1,x.2)) :=
        (PolyMap.fst.comp PolyMap.fst).pair PolyMap.snd
      exact (((T.regular s).pull rel).imp ((ih (s+1) L b).pull prev)).forallOver pixels_full
    exact ((SA.fixed (a.Active C s L)).imp (active.existsOver canvas_full)).both
      ((SA.fixed (¬a.Active C s L)).imp passive)

end EH26.Cells
