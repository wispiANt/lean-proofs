module

public import EH26.Cell48Formula
public import EH26.Cell48Order

/-! The same automorphism acts on *both* supports, retaining
coincidences. Transfer the implication itself, with all moving coordinates
bound, and separately transfer truth at the original tuple. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def image (f : Index → Index) (s : Support) : Support := ⟨s.xs.map f,s.zs.map f⟩

theorem image_id (s : Support) : image id s = s := by simp [image]

theorem image_inv {c : Index → C} (σ : Auto c) (s : Support) :
    image σ.toFun (image σ.inv s) = s := by
  simp [image,show σ.toFun ∘ σ.inv = id from funext σ.right]

def positions (s : Support) := s.xs ++ s.zs

variable (r : World C F) (vs : List F)

private theorem row (xs pool : List Index) (h : xs ⊆ pool) (d i j : Nat)
    (v : Index → Nat → F) (read : ∀ ys n, env r vs ys d n j = Data.rows v ys n j) :
    ∃ t : Term, ∀ f : Index → Index,
      t.eval (ops F) (env r vs (pool.map f)) = Data.rows v (xs.map f) i j := by
  cases e : xs[i]? with
  | none => exact ⟨.int 0,fun _ => by simp [Term.eval,Subst.zero,Data.rows,e]⟩
  | some x =>
    obtain ⟨k,a⟩ := List.getElem?_of_mem (h (List.mem_of_getElem? e))
    exact ⟨.var d k j,fun _ => by simp [Term.eval,read,Data.rows,a,e]⟩

theorem reindex (s : Support) (pool : List Index) (h : positions s ⊆ pool) :
    ∃ g, ∀ f : Index → Index, Subst.Realizes g (env r vs (pool.map f)) (ctx r (image f s)) := by
  have pick (d i j : Nat) : ∃ t : Term, ∀ f : Index → Index,
      t.eval (ops F) (env r vs (pool.map f)) = ctx r (image f s) d i j := by
    have x : s.xs ⊆ pool := fun _ m => h (List.mem_append_left _ m)
    have z : s.zs ⊆ pool := fun _ m => h (List.mem_append_right _ m)
    match d with
    | 0 | 1 | _+6 => exact ⟨.int 0,fun _ => Subst.zero⟩
    | 2 => exact ⟨.var 3 i j,fun _ => rfl⟩
    | 3 => exact row r vs _ _ x 1 i j r.X (fun _ _ => rfl)
    | 4 => exact row r vs _ _ z 1 i j r.X (fun _ _ => rfl)
    | 5 => exact row r vs _ _ z 2 i j r.Z (fun _ _ => rfl)
  exact ⟨fun d i j => (pick d i j).choose,fun f d i j => (pick d i j).choose_spec f⟩

theorem same (h : Good r vs) (σ : Auto r.color) (pool : List Index) (inc : Increasing pool) :
    Same (env r vs (pool.map id)) (env r vs (pool.map σ.toFun)) := by
  rw [List.map_id]
  exact h.same _ _ inc (List.pairwise_map.mpr (inc.imp (fun {i j} => (σ.order i j).mpr)))
    (by rw [List.map_map,show r.color ∘ σ.toFun = r.color from funext σ.paint])

theorem rawSame (h : Good r vs) (σ : Auto r.color) (s : Support) :
    Same (ctx r s) (ctx r (image σ.toFun s)) := by
  obtain ⟨pool,inc,sub⟩ := sorted (positions s)
  obtain ⟨g,real⟩ := reindex r vs s pool sub
  simpa only [image_id] using (same r vs h σ pool inc).substitute g (real id) (real σ.toFun)

theorem contains (h : Good r vs) (σ : Auto r.color) (s : Support) (p : Sentence) :
    test p (ctx r s) vs ↔ test p (ctx r (image σ.toFun s)) vs := by
  obtain ⟨pool,inc,sub⟩ := sorted (positions s)
  obtain ⟨g,real⟩ := reindex r vs s pool sub
  let u : Env Term := fun d i j => if d < vs.length then
    if i = 0 ∧ j = 0 then .var 0 0 d else .int 0 else g (d-vs.length) i j
  have ok (f : Index → Index) :
      Subst.Realizes u (env r vs (pool.map f)) (binders (ctx r (image f s)) vs) := by
    intro d i j
    unfold u
    split
    · rename_i lt
      split
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        exact (coord _ _ d lt).symm
      rename_i ne
      rw [Term.eval]
      suffices ∀ xs : List F, d < xs.length →
          (ops F).int 0 = binders (ctx r (image f s)) xs d i j from this vs lt
      clear lt
      intro xs
      induction xs generalizing d with
      | nil => simp
      | cons x xs ih =>
        intro lt
        cases d with
        | zero => simp [binders,Cells.Fiber.push,extend,Nat.lt_one_iff]; grind
        | succ d => exact ih _ (by simpa using lt)
    rename_i large
    refine (real f (d-vs.length) i j).trans ?_
    have eq := shifted (ctx r (image f s)) vs (d-vs.length) i j
    simp only [Term.eval,Nat.add_sub_of_le (Nat.le_of_not_lt large)] at eq
    exact eq.symm
  simpa only [image_id] using! (same r vs h σ pool inc).substitute u (ok id) (ok σ.toFun) p

def all : Nat → Sentence → Sentence
  | 0,p => p
  | n+1,p => .neg (.ex 1 1 (.neg (all n p)))

theorem binders_append (e : Env F) (xs : List F) (x : F) :
    binders e (xs++[x]) = binders (Cells.Fiber.push x e) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Cells.Fiber.push a) ih

theorem all_iff (k : Nat) (p : Sentence) (e : Env F) :
    (all k p).holds (ops F) e ↔ ∀ xs : List F, xs.length = k → test p e xs := by
  induction k generalizing e with
  | zero =>
    constructor
    · intro h xs len
      rw [List.length_eq_zero_iff.mp len]
      exact h
    exact fun h => h [] rfl
  | succ k ih =>
    change (¬ (Sentence.ex 1 1 _).holds (ops F) e) ↔ _
    rw [Cells.Fiber.one]
    simp only [Cells.Fiber.Eval,Sentence.holds,not_exists,Classical.not_not,ih]
    constructor
    · intro h xs len
      rcases split_last xs with rfl|⟨ys,a,rfl⟩
      · simp at len
      rw [test,binders_append]
      exact h a ys (by simpa using len)
    intro h a ys len
    simpa only [test,binders_append] using h (ys++[a]) (by simp [len])

def Imp (k : Nat) (p q : Sentence) (e v : Env F) :=
  ∀ xs : List F, xs.length = k → test p e xs → test q v xs

theorem transfer (h : Good r vs) (σ : Auto r.color) (s t : Support) (p q : Sentence) (k : Nat) :
    Imp k p q (ctx r s) (ctx r t) ↔
    Imp k p q (ctx r (image σ.toFun s)) (ctx r (image σ.toFun t)) := by
  obtain ⟨pool,inc,sub⟩ := sorted (positions s ++ positions t)
  obtain ⟨g,left⟩ := reindex r vs s pool (fun _ m => sub (List.mem_append_left _ m))
  obtain ⟨u,right⟩ := reindex r vs t pool (fun _ m => sub (List.mem_append_right _ m))
  let w := all k (.neg (.both (Subst.apply (raise g k) p) (.neg (Subst.apply (raise u k) q))))
  have inst (f : Index → Index) :
      w.holds (ops F) (env r vs (pool.map f)) ↔
      Imp k p q (ctx r (image f s)) (ctx r (image f t)) := by
    unfold w Imp
    rw [all_iff]
    apply forall_congr'
    intro xs
    apply forall_congr'
    intro len
    rw [← len]
    simp only [test,Sentence.holds,Subst.holds (raised (left f) xs),
      Subst.holds (raised (right f) xs),not_and,Classical.not_not]
  simpa only [image_id] using (inst id).symm.trans ((same r vs h σ pool inc w).trans (inst σ.toFun))

end EH26.Frame.Cell48
