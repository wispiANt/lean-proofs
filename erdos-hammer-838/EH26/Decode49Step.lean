module

public import EH26.MinimalDecode

/-! Recover one deleted coordinate by a single ordered-field
formula. Substitution under an additional free scalar gives the graph
of any previously named coordinate over the reduced program. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]

/-- Read the previous parameter row and exterior from the restored
scalar followed by the current row and exterior. -/
def reinsert (m : Nat) : Env Term
  | 0,_,j => if j < m then .var 1 0 j else if j = m then .var 0 0 0 else .var 1 0 (j-1)
  | 3,i,j => .var 4 (4*i) j
  | _,_,_ => .int 0

theorem reinsert_ok (r : World C F) (s : Support) (t : List Bool) (g : Sentence)
    (v xs : List F) (z : F) :
    Subst.Realizes (reinsert v.length)
      (Fiber.push z (env (reduce r s t v.length g) (v ++ xs) []))
      (env (restrict r t) (v ++ z::xs) []) := by
  intro l i j
  match l with
  | 0 =>
    by_cases h : j < v.length
    · simp [reinsert,h,Term.eval,Fiber.push,extend,env,List.getElem?_append_left h]
    rw [reinsert,if_neg h,env,List.getElem?_append_right (by omega)]
    by_cases e : j = v.length
    · subst j
      rw [if_pos rfl,Nat.sub_self]
      rfl
    rw [if_neg e]
    change (v ++ xs)[j-1]?.getD 0 = _
    rw [List.getElem?_append_right (by omega),show j-v.length = j-1-v.length+1 by omega]
    rfl
  | 3 =>
    change exterior r s (4*i) j = r.base i j
    rw [exterior,show 4*i%4=0 by omega,show 4*i/4=i by omega]
    rfl
  | 1 | 2 | _+4 => exact Subst.zero (F:=F)

def exchange : Env Term
  | 0,i,j => .var 1 i j
  | 1,i,j => .var 0 i j
  | d+2,i,j => .var (d+2) i j

theorem exchange_ok (e : Env F) (x z : F) :
    Subst.Realizes exchange (Fiber.push z (Fiber.push x e)) (Fiber.push x (Fiber.push z e)) := by
  intro d i j
  match d with
  | 0 | 1 | _+2 => rfl

def restore (m : Nat) (g p : Sentence) : Sentence :=
  .ex 1 1 (.both (Subst.apply Fiber.skip (Subst.apply (Subst.lift (graphEnv m)) g))
    (Subst.apply exchange (Subst.apply (Subst.lift (reinsert m)) p)))

theorem restore_ok {m : Nat} {g p : Sentence} {e u : Env F} {z a : F}
    (single : Fiber.Unique (Subst.apply (Subst.lift (graphEnv m)) g) e z)
    (read : Subst.Realizes (reinsert m) (Fiber.push z e) u)
    (name : Fiber.Unique p u a) : Fiber.Unique (restore m g p) e a := by
  intro x
  unfold Fiber.Eval restore
  rw [Fiber.one]
  change (∃ y, Fiber.Eval _ (Fiber.push x e) y ∧ Fiber.Eval _ (Fiber.push x e) y) ↔ _
  unfold Fiber.Unique at single
  simp only [Fiber.skipped,single,exists_eq_left]
  exact (Subst.holds (exchange_ok e x z) _).trans
    ((Subst.holds (Subst.extend_ok read (fun (_ _ : Fin 1) => x)) p).trans (name x))

/-- The empty word supplies the defining graph. Every other restored
test uses the same scalar because its graph is unique. -/
theorem expanded (r : World C F) (s : Support) (t : List Bool) (g : Sentence)
    (v xs : List F) (h : Meets (reduce r s t v.length g) (v ++ xs)) :
    ∃ z, (-1 < z ∧ z < 1) ∧ Meets (restrict r t) (v ++ z::xs) ∧
      ∀ (p : Sentence) (a : F), Fiber.Unique p (env (restrict r t) (v ++ z::xs) []) a →
        Fiber.Unique (restore v.length g p) (env (reduce r s t v.length g) (v ++ xs) []) a := by
  let no := fun _ : Index => False
  let d := focus r v 0 xs no no
  let w : Matrix F 1 v.length := Word46.vector v rfl
  have vec : List.ofFn (w 0) = v := by
    apply List.ext_getElem <;> simp [w,Word46.vector]
  have test (is : List Index) (hi : Increasing is) (a : Sentence)
      (m : a ∈ goalsAt r v.length (is.map (r.color ∘ copy t))) :
      ∃ z, Fiber.Unique g (d.ctx s []) z ∧ d.Test ⟨[],[]⟩ z (is.map (copy t)) w a := by
    apply (insert_iff r v 0 xs no no s t g w is a).mp
    rw [vec]
    exact h is hi _ (List.mem_map.mpr ⟨a,m,rfl⟩)
  obtain ⟨z,hz,b⟩ := test [] (by simp [Increasing])
    (Subst.apply (readAll v.length) (bound v.length))
    (List.mem_append_left _ List.mem_cons_self)
  refine ⟨z,?_,?_,?_⟩
  · have k := (Subst.holds (read_ok r v z xs no no []) (bound v.length)).mp b
    rw [box_iff] at k
    simpa [env] using k
  · intro is hi a ha
    obtain ⟨u,hu,ok⟩ := test is hi (Subst.apply (readAll v.length) a)
      (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    have eq : u = z := (hz _).mp ((hu _).mpr rfl)
    subst u
    rw [restrict_env]
    exact (Subst.holds (read_ok r v z xs no no (is.map (copy t))) a).mp ok
  intro p a ha
  refine restore_ok ?_ (reinsert_ok r s t g v xs z) ha
  have real := graph_ok r v 0 xs no no s t g w []
  rw [vec] at real
  intro y
  exact (Subst.holds (Subst.extend_ok real (fun (_ _ : Fin 1) => y)) g).trans (hz y)

end EH26.Frame.Min47
