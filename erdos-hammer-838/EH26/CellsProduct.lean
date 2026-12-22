module

public import EH26.CellsProject

/-! Separate the parameter and domain factors in each monomial. A
common feature list can subsequently be enlarged without changing
the value represented by a row. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni
open scoped Classical

variable {A D : Type} {B : Basis A} {C : Basis D}

abbrev Tensor (A D : Type) := (A → R) × (D → R)

def sum : List (Tensor A D) → A → D → R
  | [], _, _ => 0
  | (c,p)::l, a, x => c a * p x + sum l a x

def cross (u v : Tensor A D) : Tensor A D :=
  (fun a => u.1 a * v.1 a,fun x => u.2 x * v.2 x)

theorem sum_append (l k : List (Tensor A D)) (a : A) (x : D) :
    sum (l++k) a x = sum l a x + sum k a x := by
  induction l with
  | nil => simp only [List.nil_append,sum]; grind
  | cons t l ih =>
    cases t
    rw [List.cons_append,sum,sum,ih]; grind

theorem sum_cross (l k : List (Tensor A D)) (a : A) (x : D) :
    sum (pairs cross l k) a x = sum l a x * sum k a x := by
  have aux (t : Tensor A D) :
      sum (k.map (cross t)) a x = t.1 a * t.2 x * sum k a x := by
    induction k with
    | nil => rw [List.map_nil,sum]; grind
    | cons u k ih =>
      cases u
      simp only [List.map_cons, cross, sum] at ih ⊢; rw [ih]; grind
  induction l with
  | nil => simp only [pairs,List.flatMap_nil,sum]; grind
  | cons t l ih =>
    have eq : pairs cross (t::l) k = k.map (cross t) ++ pairs cross l k := rfl
    rw [eq,sum_append,aux,ih,sum]; grind

theorem Alg.separate {f} (h : Alg (B ⊗ᵣ C) f) :
    ∃ l : List (Tensor A D), (∀ t ∈ l, Alg C t.2) ∧ ∀ a d, sum l a d = f (a,d) := by
  induction h with
  | coord h =>
    cases h with
    | @fst f h => exact ⟨[(f,fun _ => 1)],by simpa using Alg.const (B:=C) 1,
        fun _ _ => by rw [sum,sum]; grind⟩
    | @snd f h => exact ⟨[(fun _ => 1,f)],by simpa using Alg.coord h,
        fun _ _ => by rw [sum,sum]; grind⟩
  | const r => exact ⟨[(fun _ => r,fun _ => 1)],by simpa using Alg.const (B:=C) 1,
      fun _ _ => by rw [sum,sum]; grind⟩
  | add _ _ i j =>
    obtain ⟨l,p,u⟩ := i
    obtain ⟨k,q,v⟩ := j
    exact ⟨l++k,fun t ht => (List.mem_append.mp ht).elim (p t) (q t),
      fun a d => by rw [sum_append,u,v]⟩
  | mul _ _ i j =>
    obtain ⟨l,p,u⟩ := i
    obtain ⟨k,q,v⟩ := j
    refine ⟨pairs cross l k,fun t ht => ?_,fun a d => by rw [sum_cross,u,v]⟩
    obtain ⟨b,hb,c,hc,rfl⟩ := pair_mem.mp ht
    exact (p b hb).mul (q c hc)

def vector (l : List (D → R)) (x : D) : Row := fun i => l.getD i (fun _ => 0) x

theorem vector_alg {l : List (D → R)} (h : ∀ t ∈ l, Alg C t) (i : Nat) :
    Alg C (fun x => vector l x i) := algebraic h (.var 0 0 i)

theorem dot_add (n : Nat) (a b x : Row) :
    dot n (fun i => a i + b i) x = dot n a x + dot n b x := by
  induction n with
  | zero => rw [dot,dot,dot]; grind
  | succ n ih => rw [dot,dot,dot,ih]; grind

theorem dot_single (n j : Nat) (c : R) (x : Row) :
    dot n (fun i => if i = j then c else 0) x = if j < n then c * x j else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih]
    repeat' split
    all_goals grind

theorem represent (l : List (Tensor A D)) (u : List (D → R))
    (h : l.map Prod.snd ⊆ u) :
    ∃ r : A → Row, ∀ a d, dot u.length (r a) (vector u d) = sum l a d := by
  induction l with
  | nil =>
    refine ⟨fun _ i => if i = u.length then 0 else 0,fun _ _ => ?_⟩
    rw [dot_single,sum,if_neg (Nat.lt_irrefl _)]
  | cons t l ih =>
    obtain ⟨c,p⟩ := t
    have mem : p ∈ u := h List.mem_cons_self
    obtain ⟨r,hr⟩ := ih (fun _ e => h (List.mem_cons_of_mem _ e))
    refine ⟨fun a i => (if i = u.idxOf p then c a else 0) + r a i,fun a d => ?_⟩
    rw [dot_add,dot_single,if_pos (List.idxOf_lt_length_of_mem mem),hr,sum]
    have v : vector u d (u.idxOf p) = p d := params_ok u d p mem
    rw [v]

end EH26.Cells
