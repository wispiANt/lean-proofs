module

public import EH26.Seed48Table

/-! Name initial frame entries using both exterior sample lists.
The right samples are allowed in the definition of Y. They are not
included in the raw fixed data of the resulting program. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {m : Nat}
variable (d : Data C F) (l r xs : List Index)

def raw (ys : List Index) := d.ctx ⟨[],[]⟩ ys

def outside (n k : Nat) : Env Term :=
  fun a i j => if a < 2 then .var a (if i < n then i else k+i) j else .var a i j

theorem outside_ok :
    Subst.Realizes (outside l.length xs.length) (raw d (l ++ (xs ++ r))) (raw d (l++r)) := by
  intro a i j
  by_cases u : a < 2
  · rw [outside,if_pos u,Term.eval]
    by_cases b : i < l.length
    · rw [if_pos b]
      match a with
      | 0 | 1 => simp [raw,Data.ctx,Data.rows,List.getElem?_append_left b]
      | _+2 => omega
    rw [if_neg b]
    have c : l.length ≤ i := by omega
    have v : l.length ≤ xs.length+i := by omega
    have w : xs.length ≤ xs.length+i-l.length := by omega
    match a with
    | 0 | 1 =>
      simp only [raw,Data.ctx,Data.rows,List.getElem?_append_right v,
        List.getElem?_append_right c,List.getElem?_append_right w,
        show xs.length+i-l.length-xs.length=i-l.length by omega]
    | _+2 => omega
  rw [outside,if_neg u]
  match a with
  | 0 | 1 => omega
  | 2 | 3 | 4 | 5 | _+6 => rfl

def interior (n k : Nat) : Env Term
  | 0,_,j => .var 0 0 j
  | 1,i,j => if i < k then .var 1 (n+i) j else .int 0
  | 2,i,j => if i < k then .var 2 (n+i) j else .int 0
  | 3,i,j => .var 3 i j
  | _,_,_ => .int 0

def world (goals : List C → List Sentence) : World C F :=
  ⟨d.color,d.colors,d.X,d.Z,d.fixed,goals⟩

theorem interior_ok (a : Fin m → F) (goals : List C → List Sentence) :
    Subst.Realizes (interior l.length xs.length)
      (addRow (raw d (l ++ (xs ++ r))) a) (env (world d goals) (List.ofFn a) xs) := by
  intro t i j
  match t with
  | 0 =>
    simp [interior,addRow,extend,Term.eval,env,List.getElem?_ofFn]
    split <;> simp [Subst.zero]
  | 1 | 2 =>
    by_cases h : i < xs.length
    · simp [interior,h,addRow,extend,Term.eval,env,raw,world,Data.ctx,Data.rows,
        List.getElem?_append_right,List.getElem?_append_left]
    · simp [interior,h,Term.eval,Subst.zero,env,Data.rows]
  | 3 => rfl
  | _+4 => exact Subst.zero (F:=F)

/-- Each definition is independent of all active positions. -/
def name (j : Fin m) (n k : Nat) (p : Sentence) :=
  Subst.apply (fun a i b => match a with
    | 0 => if i = 0 ∧ b = 0 then .var 0 0 j.val else .int 0
    | u+1 => (outside n k u i b).up) p

theorem name_ok (a : Fin m → F) (j : Fin m) (p : Sentence) :
    (name j l.length xs.length p).holds (ops F) (addRow (raw d (l ++ (xs ++ r))) a) ↔
      p.holds (ops F) (adj (raw d (l++r)) (a j)) := by
  apply Subst.holds
  intro k i b
  cases k with
  | zero =>
    by_cases h : i = 0 <;> by_cases u : b = 0 <;>
      simp [h,u,adj,addRow,extend,Term.eval,j.isLt]
  | succ k =>
    exact (Term.up_eval _ (fun (_ : Fin 1) => a) _ _).trans (outside_ok d l r xs k i b)

def query (n k : Nat) (defs : Fin m → Sentence) (p : Sentence) :=
  Sentence.ex 1 m (.both (.all (List.finRange m) (fun j => name j n k (defs j)))
    (Subst.apply (interior n k) p))

theorem query_ok (a : Fin m → F) (defs : Fin m → Sentence)
    (h : ∀ j, Cells.Fiber.Unique (defs j) (raw d (l++r)) (a j))
    (goals : List C → List Sentence) (p : Sentence) :
    (query l.length xs.length defs p).holds (ops F) (raw d (l ++ (xs ++ r))) ↔
      p.holds (ops F) (env (world d goals) (List.ofFn a) xs) := by
  rw [query,Sentence.one_row]
  have ok (b : Fin m → F) (j : Fin m) :=
    (name_ok d l r xs b j (defs j)).trans (h j (b j))
  constructor
  · rintro ⟨b,u,v⟩
    have eq : b = a := by
      funext j
      exact (ok b j).mp ((Sentence.all_iff _ _ _ _).mp u j (by simp [List.finRange]))
    subst b
    exact (Subst.holds (interior_ok d l r xs a goals) p).mp v
  exact fun t => ⟨a,(Sentence.all_iff _ _ _ _).mpr (fun j _ => (ok a j).mpr rfl),
    (Subst.holds (interior_ok d l r xs a goals) p).mpr t⟩

structure Profile (J : Window) : Prop where
  paint : Index.painted d.color
  full : ∀ c, c ∈ d.colors
  exterior : ∀ ys, J.On ys → Increasing (l ++ (ys ++ r))
  same : ∀ ys zs, Increasing ys → Increasing zs → ys.map d.color = zs.map d.color →
    Trajectory.Same (raw d ys) (raw d zs)

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def program (t : List Bool) (m : Nat) (goals : List C → List Sentence) :=
  restrict (world d (fun cs => (goals cs).map (swap m true))) t

theorem initial {J : Window} (h : Profile d l r J) (a : Fin m → F)
    (defs : ∀ j, Field47.Defined (raw d (l++r)) (a j))
    (goals : List C → List Sentence) (finite : ∀ cs, 2 < List.length cs → goals cs = [])
    (valid : ∀ ys, J.On ys → ∀ p ∈ goals (ys.map d.color),
      p.holds (ops F) (env (world d goals) (List.ofFn a) ys)) :
    ∃ t, Good (program d t m goals) (boxed a) ∧
      ∀ ys, Increasing ys → J.On (ys.map (copy t)) := by
  obtain ⟨t,inside⟩ := on_copy J
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice defs
  refine ⟨t,⟨restriction h.paint t,h.full,⟨2,?_⟩,?_,?_,?_⟩,inside⟩
  · intro cs hc
    simp [program,restrict,world,finite cs hc]
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact small _
  · intro ys hy p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    unfold program
    rw [restrict_env]
    apply (decode _ _ _ _).mpr
    exact valid _ (inside ys hy) q (by rw [List.map_map]; exact hq)
  intro ys zs hy hz eq p
  unfold program
  rw [restrict_env,restrict_env]
  have k := h.same _ _ (h.exterior _ (inside ys hy)) (h.exterior _ (inside zs hz))
    (by simp only [List.map_append,List.map_map]; rw [show ys.map (d.color ∘ copy t) =
      zs.map (d.color ∘ copy t) from eq])
  have len : (ys.map (copy t)).length = (zs.map (copy t)).length := by
    simpa using congrArg List.length eq
  let q := swap m false p
  have u := query_ok d l r (ys.map (copy t)) a f hf goals q
  have w := query_ok d l r (zs.map (copy t)) a f hf goals q
  rw [len] at u
  exact (encode (world d goals) _ a p).symm.trans
    (u.symm.trans ((k _).trans (w.trans (encode (world d goals) _ a p))))

end EH26.Frame.Seed48
