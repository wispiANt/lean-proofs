module

public import EH26.Table64Expand

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Field-uniform coefficient codes without a placed profile. The compiler
uses the first occurrence of a word in the finite layout. -/
namespace EH26.Frame.Table64
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural Lead52
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Syntax60 Fill62
open Model56 (Input Sample observe)
attribute [local instance] Input.field Input.lt
variable {A B : Type} (C : Cert A B) (cs : List B)
variable {K : Type} [Lean.Grind.Field K] [LT K]
noncomputable def rawCol (u : Fin cs.length → Tape K) : Columns K (fun _ : Fin cs.length => C.n) :=
  fun r i => (C.layout.terms i).eval (ops K) (row C.s (u r))

def Represents (f : Sample (.play C.s C.l) cs.length)
    (p : Role C cs → Code C) :=
  ∀ (K : Type) [Lean.Grind.Field K] [LT K],
    ∃ T, Multilinear T ∧
      (∀ E : Coeff50.Entry C.layout → K, evalCode C E ∘ p = coefficient T (columns C cs E)) ∧
      ∀ u : Fin cs.length → Tape K, ∀ hu : ∀ r, Typed (.play C.s C.l) (u r),
        T (rawCol C cs u) = f ⟨K,inferInstance,inferInstance,u,hu⟩

def merge (op : Term → Term → Term) (p q : Code C) : Code C :=
  (fun d => if d%2 = 0 then p.1 (d/2) else q.1 (d/2),
    op (Subst.term (fun d i j => .var (d*2) i j) p.2)
       (Subst.term (fun d i j => .var (d*2+1) i j) q.2))

theorem merged (E : Coeff50.Entry C.layout → K) (p q : Code C) :
    evalCode C E (merge C .add p q) = evalCode C E p + evalCode C E q ∧
    evalCode C E (merge C .mul p q) = evalCode C E p * evalCode C E q := by
  let e : Env K := fun d i j => E ((merge C .add p q).1 d i j)
  have left : Subst.Realizes (fun d i j => .var (d*2) i j) e
      (fun d i j => E (p.1 d i j)) := by
    intro d i j
    simp [e,merge,Term.eval]
  have right : Subst.Realizes (fun d i j => .var (d*2+1) i j) e
      (fun d i j => E (q.1 d i j)) := by
    intro d i j
    simp [e,merge,Term.eval,show (d*2+1)%2 = 1 by omega,show (d*2+1)/2 = d by omega]
  have cong (f : K → K → K) {a b c d} (p : a = b) (q : c = d) : f a c = f b d := by rw [p,q]
  exact ⟨cong (· + ·) (Subst.eval left p.2) (Subst.eval right q.2),
    cong (· * ·) (Subst.eval left p.2) (Subst.eval right q.2)⟩


abbrev Family := Role C cs → Code C

def join (p q : Family C cs) : Family C cs := fun k => merge C .add (p k) (q k)

theorem add (f g : Sample (.play C.s C.l) cs.length) (p q : Family C cs)
    (hp : Represents C cs f p) (hq : Represents C cs g q) :
    Represents C cs (fun x => f x + g x) (join C cs p q) := by
  intro K _ _
  obtain ⟨T,hT,cp,fp⟩ := hp K
  obtain ⟨S,hS,cq,fq⟩ := hq K
  have cong (f : K → K → K) {a b c d} (p : a = b) (q : c = d) : f a c = f b d := by rw [p,q]
  refine ⟨_,plus hT hS,?_,fun u hu => ?_⟩
  · intro E
    funext k
    exact (merged C E _ _).1.trans (cong (· + ·) (congrFun (cp E) k) (congrFun (cq E) k))
  exact cong (· + ·) (fp u hu) (fq u hu)

def productCode (base : Code C) (j : Fin cs.length → Fin (C.n))
    (k : Role C cs) (rs : List (Fin cs.length)) :=
  rs.foldr (fun r p => merge C .mul (fun _ _ _ => ⟨cs.get r,j r,k r⟩,.var 0 0 0) p) base

theorem product_eval (E : Coeff50.Entry C.layout → K) (base : Code C)
    (j : Fin cs.length → Fin (C.n)) (k : Role C cs)
    (rs : List (Fin cs.length)) :
    evalCode C E (productCode C cs base j k rs) =
      monomial (fun r => columns C cs E r (k r)) j (evalCode C E base) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold productCode monomial at *
    rw [List.foldr_cons,(merged C E _ _).2,ih]
    rfl


structure Basis where
  degree : Nat
  pos : 0 < C.n
  dim : ∀ b, 0 < C.layout.dim b
  size : C.n = width (.play C.s C.l) degree
  terms : ∀ i, C.layout.terms i = Place49.terms C.s C.l degree (i.cast size)

variable (L : Basis C)

def position (w : List Place49.Slot) : Fin C.n :=
  let i := (words (cells (.play C.s C.l)) L.degree).idxOf w
  if h : i < C.n then ⟨i,h⟩ else ⟨0,L.pos⟩

theorem atIndex {X : Type} [BEq X] [LawfulBEq X] {x : X} {xs : List X} (mem : x ∈ xs) :
    xs.get ⟨xs.idxOf x,List.idxOf_lt_length_of_mem mem⟩ = x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp
    simpa [List.idxOf_cons,show (y == x) = false by simpa using h] using
      ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

theorem correct (w : List Place49.Slot) (sub : w ⊆ cells (.play C.s C.l)) (size : w.length ≤ L.degree) :
    C.layout.terms (position C L w) = product C.s w := by
  have mem := word_mem _ _ w sub size
  have lt : (words (cells (.play C.s C.l)) L.degree).idxOf w < C.n := by
    rw [L.size]
    exact List.idxOf_lt_length_of_mem mem
  rw [L.terms,terms,position,dif_pos lt]
  apply congrArg (product C.s)
  exact atIndex mem

def base (z : Int) : Code C :=
  (fun _ _ _ => ⟨C.l.dummy,⟨0,L.pos⟩,⟨0,L.dim _⟩⟩,.int z)

def leaf (w : Words cs.length) (z : Int) : Family C cs :=
  fun k => productCode C cs (base C L z) (fun r => position C L (w r)) k (List.finRange cs.length)

theorem realize_piece (w : Words cs.length) (ok : legal (.play C.s C.l) L.degree w) (z : Int) :
    Represents C cs (fun x => piece x.tape w z (List.finRange cs.length)) (leaf C cs L w z) := by
  intro K _ _
  let d := fun _ : Fin cs.length => C.n
  let j := fun r => position C L (w r)
  refine ⟨_,linear (d:=d) j ((ops K).int z) _ rows_distinct (by simp [List.finRange]),?_,?_⟩
  · exact fun E => funext (fun k => product_eval C cs E (base C L z) j k _)
  intro u hu
  have eq (r) : rawCol C cs u r (j r) = evalWord (u r) (w r) := by
    rw [rawCol,show C.layout.terms (j r) = product C.s (w r) from
      correct C L _ (ok r).1 (ok r).2]
    exact product_ok _ _ (ok r).1
  simp only [monomial,piece,eq]

def codes (t : Term) : Family C cs :=
  expand (.play C.s C.l) (join C cs) t (leaf C cs L) (fun _ => []) 1

theorem valid (t : Term) (limit : degree t ≤ L.degree) :
    Fill62.Valid C cs t (codes C cs L t) := by
  have h := expanded (F:=Input.K) (n:=cs.length) (.play C.s C.l) (join C cs)
    Input.tape Input.typed t (Represents C cs) (add C cs) 0 (leaf C cs L)
    (fun w ok => realize_piece C cs L w (fun r => ⟨(ok r).1,by
      simpa using Nat.le_trans (ok r).2 (Nat.add_le_add_left limit 0)⟩))
    (fun _ => []) (by simp [legal]) 1
  simp only [empty_piece,Lean.Grind.Semiring.one_mul] at h
  exact h

end EH26.Frame.Table64
