module

public import EH26.CellsProduct

/-! Every fixed-format semialgebraic test has a finite linear lift,
with features polynomial in domain coordinates. No coefficients or
domain coordinates are drawn from a prescribed finite grid. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni
open scoped Classical

variable {A D : Type} {B : Basis A} {C : Basis D}

def Linearizable (C : Basis D) (P : A × D → Prop) :=
  ∃ l : List (D → R), (∀ t ∈ l, Alg C t) ∧
    ∀ u, l ⊆ u → ∃ forms : List (A → Row), ∀ a x y,
      Fixed u.length (forms.map (· a)) (vector u x) (vector u y) → (P (a,x) ↔ P (a,y))

private theorem comparison {f g} (h : Alg (B ⊗ᵣ C) f) (k : Alg (B ⊗ᵣ C) g)
    (rel : R → R → Prop)
    (read : ∀ a b c d, (a < b ↔ c < d) → (a = b ↔ c = d) → (rel a b ↔ rel c d)) :
    Linearizable C (fun x => rel (f x) (g x)) := by
  obtain ⟨l,p,v⟩ := (h.sub k).separate
  refine ⟨l.map Prod.snd,fun t ht => ?_,fun u hu => ?_⟩
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact p b hb
  obtain ⟨r,hr⟩ := represent l u hu
  refine ⟨[r],fun a x y e => ?_⟩
  have z := e (r a) List.mem_cons_self
  rw [hr,hr,v,v,sign_sub] at z
  exact read _ _ _ _ z.1 z.2

theorem SA.linearizable {p} (h : SA (B ⊗ᵣ C) p) : Linearizable C p := by
  induction h with
  | fixed _ => exact ⟨[],by simp,fun _ _ => ⟨[],fun _ _ _ _ => Iff.rfl⟩⟩
  | eq h k => exact comparison h k Eq (fun _ _ _ _ _ e => e)
  | lt h k => exact comparison h k (· < ·) (fun _ _ _ _ e _ => e)
  | neg _ i =>
    obtain ⟨l,p,v⟩ := i
    refine ⟨l,p,fun u hu => ?_⟩
    obtain ⟨r,hr⟩ := v u hu
    exact ⟨r,fun a x y e => not_congr (hr a x y e)⟩
  | both _ _ i j =>
    obtain ⟨l,p,v⟩ := i
    obtain ⟨m,q,w⟩ := j
    refine ⟨l++m,fun t ht => (List.mem_append.mp ht).elim (p t) (q t),fun u hu => ?_⟩
    obtain ⟨r,hr⟩ := v u (fun _ e => hu (List.mem_append_left _ e))
    obtain ⟨s,hs⟩ := w u (fun _ e => hu (List.mem_append_right _ e))
    refine ⟨r++s,fun a x y e => ?_⟩
    rw [List.map_append] at e
    exact and_congr (hr a x y (fun _ t => e _ (List.mem_append_left _ t)))
      (hs a x y (fun _ t => e _ (List.mem_append_right _ t)))

theorem lift_exists {test : A → D → Prop}
    (h : SA (B ⊗ᵣ C) (fun x => test x.1 x.2)) :
    ∃ P : Lift test, ∀ i, Alg C (fun d => P.features d i) := by
  obtain ⟨l,p,v⟩ := h.linearizable
  obtain ⟨r,hr⟩ := v l (List.Subset.refl _)
  exact ⟨⟨l.length,vector l,r,hr⟩,vector_alg p⟩

/-- Arbitrary real-valued functions of an external test index can
serve as parameters. Finiteness is in the number of functions used. -/
def external (A : Type) : Basis A := fun _ => True

theorem SA.tag {I : Type} {tag : A → I} (l : List I) (valid : ∀ a, tag a ∈ l)
    {p : I → A × D → Prop} (h : ∀ i ∈ l, SA (external A ⊗ᵣ C) (p i)) :
    SA (external A ⊗ᵣ C) (fun z => p (tag z.1) z) := by
  have filter (i : I) : SA (external A ⊗ᵣ C) (fun z => tag z.1 = i) := by
    let f : A → R := fun a => if tag a = i then 1 else 0
    have h : Alg (external A ⊗ᵣ C) (fun z => f z.1) := .coord (.fst trivial)
    exact (SA.eq h (Alg.const 1)).congr (by
      intro z; unfold f; have := R.pos_one; split <;> grind)
  refine (SA.every l (p:=fun i z => tag z.1 = i → p i z)
    (fun i hi => (filter i).imp (h i hi))).congr ?_
  exact fun z => ⟨fun k => k _ (valid _) rfl,fun k i _ e => by subst i; exact k⟩

end EH26.Cells
