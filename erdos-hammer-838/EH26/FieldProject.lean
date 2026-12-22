module

public import EH26.FieldLine
public import EH26.FieldPrune

/-! Projection of one sign tree, then of a whole matrix. A successful
path contributes a simultaneous sign problem on a line. Coordinates
outside the matrix never receive existential witnesses. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field
open Tree Poly

variable {F : Type} {o : Ops F} (h : Line.Laws o) (e : Env F)

/-- Tests independent of the eliminated cell can stay on the outside.
This prevents long lists of unrelated tests entering the sign sum. -/
def uses (u : Cell) : Term → Bool
  | .int _ => false
  | .var n i j => decide (n = 0 ∧ (i,j) = u)
  | .add a b | .mul a b => uses u a || uses u b

theorem eval_put (u : Cell) (x : F) (a : Term) (ha : uses u a = false) :
    a.eval o (put e u x) = a.eval o e := by
  induction a with
  | int => rfl
  | var n i j =>
    simp only [uses,decide_eq_false_iff_not] at ha
    exact if_neg ha
  | add a b ih ik | mul a b ih ik =>
    simp only [uses,Bool.or_eq_false_iff] at ha
    rw [Term.eval,Term.eval,ih ha.1,ik ha.2]

def path (u : Cell) (c : Tests Term) : Tree Bool → Tree Bool
  | .leaf b => if b then Line.check c else .leaf false
  | .ask a next =>
    if uses u a then choose fun s => path u ((collect u a,s)::c) (next s)
    else branch a fun s => path u c (next s)

theorem path_iff (u : Cell) (c : Tests Term) (t : Tree Bool) :
    run h.toGround e (path u c t) = true ↔
      ∃ x, Meets h.toGround x (specialize o e c) ∧ run h.toGround (put e u x) t = true := by
  induction t generalizing c with
  | leaf b => cases b <;> simp [path,Line.check_iff e h]
  | ask a next ih =>
    rw [path]
    cases ha : uses u a with
    | false => simp only [Bool.false_eq_true,if_false,run_branch,ih,run_ask,eval_put e u _ a ha]
    | true =>
      simp only [if_true,run_choose,ih,specialize_cons,meets_cons,collect_eval e h.toRing,run_ask]
      constructor
      · rintro ⟨s,x,⟨he,hc⟩,ht⟩
        subst s
        exact ⟨x,hc,ht⟩
      · rintro ⟨x,hc,ht⟩
        exact ⟨_,x,⟨rfl,hc⟩,ht⟩

def project (u : Cell) (t : Tree Bool) := path u [] (prune (fun _ => none) t)

theorem project_iff (u : Cell) (t : Tree Bool) :
    run h.toGround e (project u t) = true ↔ ∃ x, run h.toGround (put e u x) t = true := by
  rw [project,path_iff]
  simp [Meets,specialize,run_prune h.toGround _ (fun _ => none) t (by simp)]

def projectList (l : List Cell) (t : Tree Bool) := l.foldr project t

def Agrees (l : List Cell) (e a : Env F) : Prop :=
  ∀ n i j, ¬(n = 0 ∧ (i,j) ∈ l) → a n i j = e n i j

theorem list_iff (l : List Cell) (t : Tree Bool) :
    run h.toGround e (projectList l t) = true ↔
      ∃ a, Agrees l e a ∧ run h.toGround a t = true := by
  induction l generalizing e with
  | nil =>
    constructor
    · exact fun ht => ⟨e,fun _ _ _ _ => rfl,ht⟩
    · rintro ⟨a,ha,ht⟩
      have : a = e := by funext n i j; exact ha n i j (by simp)
      exact this ▸ ht
  | cons u l ih =>
    change run h.toGround e (project u (projectList l t)) = true ↔ _
    simp only [project_iff h,ih]
    constructor
    · rintro ⟨x,a,ha,ht⟩
      refine ⟨a,?_,ht⟩
      intro n i j hij
      rw [ha n i j (fun m => hij ⟨m.1,List.mem_cons_of_mem _ m.2⟩)]
      exact if_neg (fun m => hij ⟨m.1,List.mem_cons.mpr (.inl m.2)⟩)
    · rintro ⟨a,ha,ht⟩
      refine ⟨a 0 u.1 u.2,a,?_,ht⟩
      intro n i j hij
      unfold put
      split
      · rename_i hm
        rcases hm with ⟨rfl,rfl⟩
        rfl
      · rename_i hm
        apply ha
        rintro ⟨hn,hu⟩
        exact (List.mem_cons.mp hu).elim (fun he => hm ⟨hn,he⟩) (fun hl => hij ⟨hn,hl⟩)

def cells (k d : Nat) : List Cell :=
  (List.range k).flatMap fun i => (List.range d).map fun j => (i,j)

@[simp] theorem cells_iff (k d i j : Nat) : (i,j) ∈ cells k d ↔ i < k ∧ j < d := by
  simp [cells]

theorem agrees_extend {k d : Nat} (M : Matrix F k d) :
    Agrees (cells k d) (pad o e) (extend o M e) := by
  intro n i j hv
  cases n with
  | succ n => rfl
  | zero =>
    simp only [extend,pad]
    split
    · split
      · exact False.elim (hv ⟨rfl,(cells_iff ..).mpr ⟨by assumption,by assumption⟩⟩)
      · rfl
    · rfl

theorem agrees_read {k d : Nat} {a : Env F} (ha : Agrees (cells k d) (pad o e) a) :
    a = extend o (k := k) (d := d) (fun i j => a 0 i j) e := by
  funext n i j
  cases n with
  | succ n => exact ha _ _ _ (by simp)
  | zero =>
    simp only [extend]
    split
    · split
      · rfl
      · exact ha 0 i j (by simp; omega)
    · exact ha 0 i j (by simp; omega)

def block (k d : Nat) (t : Tree Bool) := (projectList (cells k d) t).drop

theorem block_iff (k d : Nat) (t : Tree Bool) :
    run h.toGround e (block k d t) = true ↔
      ∃ M : Matrix F k d, run h.toGround (extend o M e) t = true := by
  rw [block,run_drop,list_iff]
  constructor
  · rintro ⟨a,ha,ht⟩
    exact ⟨fun i j => a 0 i j,by rw [← agrees_read e ha]; exact ht⟩
  · rintro ⟨M,ht⟩
    exact ⟨_,agrees_extend e M,ht⟩

end EH26.Sweep.Scalar.Field
