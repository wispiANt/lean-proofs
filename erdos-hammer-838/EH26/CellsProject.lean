module

public import EH26.CellsSyntax

/-! Quantify over an unrestricted archive by quantifying over just its
read coordinates. The existing real solver eliminates the resulting
block, with no assumption on dimension or complexity of the answer. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar Sweep.Scalar.Field Sweep.Scalar.Field.Uni
open scoped Classical
variable {X Y : Type} {B : Basis X} {C : Basis Y}

def params (l : List (X → R)) (x : X) : Env R :=
  fun _ _ j => l.getD j (fun _ => 0) x

theorem params_ok (l : List (X → R)) (x : X) : Records (params l x) 0 l x := by
  intro f hf
  unfold params
  rw [List.getD_eq_getElem?_getD,lookup hf]
  rfl

theorem algebraic {l : List (X → R)} (h : ∀ f ∈ l, Alg B f) (t : Term) :
    Alg B (fun x => t.eval (ops R) (params l x)) := by
  induction t with
  | int n => exact .const _
  | var d i j =>
    change Alg B (l.getD j (fun _ => 0))
    rw [List.getD_eq_getElem?_getD]
    cases e : l[j]? with
    | none => exact .const _
    | some f => exact h f (List.mem_of_getElem? e)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem semialgebraic {l : List (X → R)} (h : ∀ f ∈ l, Alg B f) (p : Sentence) :
    SA B (fun x => p.holds (ops R) (params l x)) := by
  have aux (q : Sentence) (a : Free q) : SA B (fun x => q.holds (ops R) (params l x)) := by
    induction q with
    | truth _ => exact .fixed _
    | equal t u => exact .eq (algebraic h t) (algebraic h u)
    | less t u => exact .lt (algebraic h t) (algebraic h u)
    | neg _ ih => exact (ih a).neg
    | both _ _ ih jh => exact (ih a.1).both (jh a.2)
    | ex => exact False.elim a
  exact (aux _ (eliminate_free p)).congr fun x => eliminate_iff _ R.library.laws p

theorem SA.existsOver (c : Full C) {p} (h : SA (B ⊗ᵣ C) p) :
    SA B (fun x => ∃ y, p (x,y)) := by
  obtain ⟨s,t,f,g,m⟩ := h.syntaxOf
  obtain ⟨q,hq⟩ := m s t (List.Subset.refl _) (List.Subset.refl _)
  apply (semialgebraic f (.ex 1 t.length q)).congr
  intro x
  rw [Sentence.one_row]
  have recs (v : Vec R t.length) (y : Y) (ok : ∀ j, (hj : j ∈ t) → v ⟨t.idxOf j,
      List.idxOf_lt_length_of_mem hj⟩ = j y) :
      q.holds (ops R) (extend (ops R) (k:=1) (fun _ => v) (params s x)) ↔ p (x,y) := by
    apply hq
    · exact params_ok s x
    · intro j hj
      simp only [extend,show 0 < 1 by decide,dif_pos,List.idxOf_lt_length_of_mem hj]
      exact ok j hj
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨y,hy⟩ := c (fun j => if h : t.idxOf j < t.length then v ⟨_,h⟩ else 0)
    refine ⟨y,(recs v y ?_).mp hv⟩
    intro j hj
    rw [hy j (g j hj),dif_pos (List.idxOf_lt_length_of_mem hj)]
  · rintro ⟨y,hy⟩
    refine ⟨fun i => t[i.val] y,(recs _ y ?_).mpr hy⟩
    intro j hj
    have e := lookup hj
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hj)] at e
    rw [Option.some.inj e]

theorem SA.forallOver (c : Full C) {p} (h : SA (B ⊗ᵣ C) p) :
    SA B (fun x => ∀ y, p (x,y)) :=
  (h.neg.existsOver c).neg.congr (by intro x; simp)

end EH26.Cells
