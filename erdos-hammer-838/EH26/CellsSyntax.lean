module

public import EH26.CellsFormula

/-! Translation to the existing scalar language. At depth zero reserve
one row for the finitely many bound coordinates, and at depth one a row
for all free parameters. Repeated coordinates use the same entry. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar Sweep.Scalar.Field.Uni
open scoped Classical
variable {X Y T U V : Type} {B : Basis X} {C : Basis Y}

def Records (e : Env R) (d : Nat) (l : List (X → R)) (x : X) :=
  ∀ f ∈ l, e d 0 (l.idxOf f) = f x

def Translated (B : Basis X) (C : Basis Y) (P : T → X → Y → Env R → Prop) :=
  ∃ s : List (X → R), ∃ t : List (Y → R), (∀ f ∈ s, Alg B f) ∧ (∀ g ∈ t, C g) ∧
    ∀ u v, s ⊆ u → t ⊆ v → ∃ p, ∀ x y e, Records e 1 u x → Records e 0 v y → P p x y e

theorem Translated.merge {P : T → X → Y → Env R → Prop} {Q : U → X → Y → Env R → Prop}
    {W : V → X → Y → Env R → Prop} (a : Translated B C P) (b : Translated B C Q)
    (k : T → U → V) (h : ∀ p q x y e, P p x y e → Q q x y e → W (k p q) x y e) :
    Translated B C W := by
  obtain ⟨s,t,f,g,m⟩ := a
  obtain ⟨s',t',f',g',m'⟩ := b
  refine ⟨s++s',t++t',fun i hi => ?_,fun i hi => ?_,fun u v hu hv => ?_⟩
  · exact (List.mem_append.mp hi).elim (f i) (f' i)
  · exact (List.mem_append.mp hi).elim (g i) (g' i)
  obtain ⟨p,hp⟩ := m u v (fun _ e => hu (List.mem_append_left _ e))
    (fun _ e => hv (List.mem_append_left _ e))
  obtain ⟨q,hq⟩ := m' u v (fun _ e => hu (List.mem_append_right _ e))
    (fun _ e => hv (List.mem_append_right _ e))
  exact ⟨k p q,fun x y e l r => h _ _ x y e (hp x y e l r) (hq x y e l r)⟩

private theorem parameter {f : X → R} (h : Alg B f) :
    Translated B C (fun (p : Term) x _ e => p.eval (ops R) e = f x) :=
  ⟨[f],[],by simpa using h,by simp,fun u _ hu _ =>
    ⟨.var 1 0 (u.idxOf f),fun _ _ _ he _ => he f (hu List.mem_cons_self)⟩⟩

theorem Alg.syntaxOf {f} (h : Alg (B ⊗ᵣ C) f) :
    Translated B C (fun (p : Term) x y e => p.eval (ops R) e = f (x,y)) := by
  induction h with
  | coord a =>
    cases a with
    | fst h => exact parameter (.coord h)
    | @snd g h =>
      exact ⟨[],[g],by simp,by simpa using h,fun _ v _ hv =>
        ⟨.var 0 0 (v.idxOf g),fun _ _ _ _ he => he g (hv List.mem_cons_self)⟩⟩
  | const r => exact parameter (.const r)
  | add _ _ h k => exact h.merge k Term.add (by intros; simp_all only [Term.eval]; rfl)
  | mul _ _ h k => exact h.merge k Term.mul (by intros; simp_all only [Term.eval]; rfl)

theorem SA.syntaxOf {p} (h : SA (B ⊗ᵣ C) p) :
    Translated B C (fun (t : Sentence) x y e => t.holds (ops R) e ↔ p (x,y)) := by
  induction h with
  | fixed p =>
    exact ⟨[],[],by simp,by simp,fun _ _ _ _ =>
      ⟨.truth (decide p),by simp [Sentence.holds]⟩⟩
  | eq f g =>
    exact f.syntaxOf.merge g.syntaxOf Sentence.equal
      (by intro _ _ _ _ _ a b; rw [Sentence.holds,a,b])
  | lt f g =>
    exact f.syntaxOf.merge g.syntaxOf Sentence.less
      (by intro _ _ _ _ _ a b; rw [Sentence.holds,a,b]; rfl)
  | both _ _ h k =>
    exact h.merge k Sentence.both
      (by intro _ _ _ _ _ a b; rw [Sentence.holds,a,b])
  | neg _ h =>
    obtain ⟨s,t,h,k,m⟩ := h
    refine ⟨s,t,h,k,fun u v hu hv => ?_⟩
    obtain ⟨q,hq⟩ := m _ _ hu hv
    exact ⟨.neg q,fun x y e l r => not_congr (hq x y e l r)⟩

theorem lookup {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases e : b = a
    · subst b; simp
    · rw [List.idxOf_cons]
      simp [cond_eq_if,beq_iff_eq,e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

end EH26.Cells
