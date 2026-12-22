module

public import EH26.FrameFiber
public import EH26.TrajectorySubst

/-! A singleton formula over a cut and the actual earlier coordinates
gives a total definable endpoint. Use zero on fibers lacking uniqueness. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cells.Fiber
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni EH26.Trajectory.Subst
open scoped Classical
variable {F : Type} [Lean.Grind.Field F] [LT F]

abbrev Slot := Nat × Nat × Nat
def slots : Term → List Slot
  | .int _ => []
  | .var d i j => [(d,i,j)]
  | .add a b | .mul a b => slots a ++ slots b

def used : Sentence → List Slot
  | .truth _ => []
  | .equal a b | .less a b => slots a ++ slots b
  | .both a b => used a ++ used b
  | .neg a => used a
  | .ex _ _ a => (used a).map fun (d,i,j) => (d-1,i,j)

def agreesOn (l : List Slot) (e f : Env F) :=
  ∀ d i j, (d,i,j) ∈ l → e d i j = f d i j

variable {e f : Env F}
omit [Lean.Grind.Field F] [LT F] in
theorem parts {l r : List Slot} (h : agreesOn (l++r) e f) :
    agreesOn l e f ∧ agreesOn r e f :=
  ⟨fun d i j m => h d i j (List.mem_append_left _ m),
   fun d i j m => h d i j (List.mem_append_right _ m)⟩

theorem terms (t : Term) (h : agreesOn (slots t) e f) :
    t.eval (ops F) e = t.eval (ops F) f := by
  induction t with
  | int => rfl
  | var d i j => exact h d i j List.mem_cons_self
  | add a b ha hb | mul a b ha hb =>
    simp only [Term.eval,ha (parts h).1,hb (parts h).2]

theorem formulas (p : Sentence) (h : agreesOn (used p) e f) :
    p.holds (ops F) e ↔ p.holds (ops F) f := by
  induction p generalizing e f with
  | truth => rfl
  | equal a b | less a b =>
    simp only [Sentence.holds,terms a (parts h).1,terms b (parts h).2]
  | neg _ ih => exact not_congr (ih h)
  | both _ _ a b => exact and_congr (a (parts h).1) (b (parts h).2)
  | ex k d p ih =>
    apply exists_congr
    intro M
    apply ih
    intro l i j m
    cases l with
    | zero => rfl
    | succ l => exact h l i j (List.mem_map.mpr ⟨_,m,rfl⟩)

def Eval (p : Sentence) (e : Env F) (x : F) := p.holds (ops F) (push x e)
def Unique (p : Sentence) (e : Env F) (x : F) := ∀ z, Eval p e z ↔ z = x
def endpoint (p : Sentence) (e : Env F) :=
  if h : ∃ x, Unique p e x then h.choose else 0

theorem value {p : Sentence} {x : F} (h : Unique p e x) : endpoint p e = x := by
  unfold endpoint
  split
  · rename_i k
    exact (h _).mp ((k.choose_spec _).mpr rfl)
  · exact False.elim (by grind)

def skip : Env Term
  | 0,i,j => .var 0 i j
  | d+1,i,j => .var (d+2) i j

def uniqueTest (p : Sentence) : Sentence :=
  .both p (.neg (.ex 1 1 (.both (EH26.Trajectory.Subst.apply skip p)
    (.neg (.equal (.var 0 0 0) (.var 1 0 0))))))

theorem one (p : Sentence) (e : Env F) :
    (Sentence.ex 1 1 p).holds (ops F) e ↔ ∃ x, Eval p e x := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M 0 0,?_⟩
    have eq : (fun (_ _ : Fin 1) => M 0 0) = M := by
      funext i j
      rw [show i = 0 by omega, show j = 0 by omega]
    unfold Eval push
    rwa [eq]
  · rintro ⟨x,h⟩
    exact ⟨fun _ _ => x,h⟩

theorem skipped (p : Sentence) (e : Env F) (x y : F) :
    Eval (EH26.Trajectory.Subst.apply skip p) (push x e) y ↔ Eval p e y := by
  apply holds
  intro d i j
  cases d <;> rfl

theorem unique_ok (p : Sentence) (e : Env F) (x : F) :
    Eval (uniqueTest p) e x ↔ Unique p e x := by
  change (Eval p e x ∧ ¬ (Sentence.ex 1 1 _).holds (ops F) (push x e)) ↔ _
  rw [one]
  change (Eval p e x ∧ ¬ ∃ y, Eval (EH26.Trajectory.Subst.apply skip p) (push x e) y ∧ ¬ y = x) ↔ _
  simp only [skipped,Unique]
  grind

def graph (p : Sentence) : Sentence :=
  .neg (.both (.neg (uniqueTest p))
    (.neg (.both (.neg (.ex 1 1 (EH26.Trajectory.Subst.apply skip (uniqueTest p))))
      (.equal (.var 0 0 0) (.int 0)))))

theorem graph_ok (p : Sentence) (e : Env F) (x : F) :
    Eval (graph p) e x ↔ x = endpoint p e := by
  change (¬ ((¬ Eval (uniqueTest p) e x) ∧
    ¬ ((¬ (Sentence.ex 1 1 _).holds (ops F) (push x e)) ∧ x = (ops F).int 0))) ↔ _
  rw [one]
  simp only [skipped,unique_ok,zero]
  by_cases k : ∃ z, Unique p e z
  · obtain ⟨z,hz⟩ := k
    rw [value hz]
    have imp : Unique p e x → x = z := fun h => (value h).symm.trans (value hz)
    grind
  · simp [endpoint,k,show ¬ Unique p e x from fun h => k ⟨x,h⟩]

def compareTo (lo : Bool) (p : Sentence) : Sentence :=
  .ex 1 1 (.both (EH26.Trajectory.Subst.apply skip (graph p))
    (if lo then .less (.var 0 0 0) (.var 1 0 0) else .less (.var 1 0 0) (.var 0 0 0)))

theorem compare_ok (lo : Bool) (p : Sentence) (e : Env F) (x : F) :
    Eval (compareTo lo p) e x ↔
      if lo then endpoint p e < x else x < endpoint p e := by
  unfold Eval compareTo
  rw [one]
  cases lo
  · change (∃ y, Eval (EH26.Trajectory.Subst.apply skip (graph p)) (push x e) y ∧ x < y) ↔ _
    simp [skipped,graph_ok]
  · change (∃ y, Eval (EH26.Trajectory.Subst.apply skip (graph p)) (push x e) y ∧ y < x) ↔ _
    simp [skipped,graph_ok]

variable {A : Nat → F → Prop} {n : Nat} {xs : List F}

def pos (a : F) (l : List F) := if h : a ∈ l then (List.getElem?_of_mem h).choose else 0

omit [Lean.Grind.Field F] [LT F] in
theorem pos_ok {a : F} {l : List F} (h : a ∈ l) : l[pos a l]? = some a := by
  simp only [pos,dif_pos h]
  exact (List.getElem?_of_mem h).choose_spec

def vary (xs ys : List F) (a : F) :=
  if a ∈ xs then ys[pos a xs]?.getD 0 else a

def move (xs ys : List F) (e : Env F) : Env F := fun d i j => vary xs ys (e d i j)

omit [LT F] in
theorem same (xs : List F) (e : Env F) : move xs xs e = e := by
  funext d i j
  unfold move vary
  split
  · rename_i h
    rw [pos_ok h]; rfl
  · rfl

theorem pool_get (pool ys : List F) (i : Nat) :
    read pool ys ys.length i 0 = pool[i]?.getD 0 := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem coord (pool ys : List F) (i : Nat) (h : i < ys.length) :
    read pool ys i 0 0 = ys[i]?.getD 0 := by
  induction ys generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

def ref (xs pool : List F) (k : Nat) (a : F) : Term :=
  if a ∈ xs then
    if pos a xs < k then .var (pos a xs) 0 0 else .int 0
  else if a = 0 then .int 0 else .var k (pos a pool) 0

theorem ref_ok (xs pool ys : List F) (a : F)
    (ok : a ∈ xs ∨ a = 0 ∨ a ∈ pool) :
    (ref xs pool ys.length a).eval (ops F) (read pool ys) = vary xs ys a := by
  unfold ref vary
  split
  · split
    · rename_i h; exact coord _ _ _ h
    · rename_i h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
      exact zero
  · rename_i h
    split
    · rename_i t; exact zero.trans t.symm
    · rename_i t
      rw [Term.eval,pool_get,pos_ok ((ok.resolve_left h).resolve_left t)]
      rfl

theorem express (xs : List F) (e : Env F)
    (ok : ∀ d i j, e d i j ∈ xs ∨ e d i j = 0 ∨ A n (e d i j)) (p : Sentence) :
    language A n (fun ys => match ys with
      | [] => False
      | y::zs => Eval p (move xs zs e) y) := by
  intro k
  cases k with
  | zero =>
    refine ⟨[],by simp,fun _ _ => ⟨.truth false,fun ys h => ?_⟩⟩
    cases ys <;> simp_all only [List.length_cons,Nat.succ_ne_zero,Sentence.holds,Bool.false_eq_true]
  | succ k =>
    let s := ((used p).map fun (d,i,j) => e (d-1) i j).filter fun a => decide (A n a)
    refine ⟨s,fun a h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
    intro pool hp
    let g : Env Term := fun d i j => ref xs pool k (e d i j)
    refine ⟨EH26.Trajectory.Subst.apply (lift g) p,fun ys hy => ?_⟩
    cases ys with
    | nil => simp at hy
    | cons y zs =>
      have len : zs.length = k := Nat.succ.inj hy
      subst k
      let env : Env F := fun d i j => (g d i j).eval (ops F) (read pool zs)
      have real : Realizes g (read pool zs) env := fun _ _ _ => rfl
      refine Iff.trans ?_ (holds (extend_ok real (fun (_ _ : Fin 1) => y)) p).symm
      apply formulas
      intro d i j h
      cases d with
      | zero => rfl
      | succ d =>
        refine (ref_ok xs pool zs (e d i j) ?_).symm
        exact (ok d i j).imp_right fun v => v.imp_right fun u => hp _
          (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,h,rfl⟩,decide_eq_true u⟩)

theorem name (ok : ∀ d i j, e d i j ∈ xs ∨ e d i j = 0 ∨ A n (e d i j))
    {z : F} (defn : ∃ p, Unique p e z) : Named A n xs z := by
  obtain ⟨p,hp⟩ := defn
  exact ⟨fun ys => endpoint p (move xs ys e),by simp only [same,value hp],
    ⟨_,express xs e ok (compareTo true p),fun _ _ => compare_ok true _ _ _⟩,
    ⟨_,express xs e ok (compareTo false p),fun _ _ => compare_ok false _ _ _⟩⟩

end EH26.Frame.Cells.Fiber
