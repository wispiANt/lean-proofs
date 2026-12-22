module

public import EH26.Edges74

@[expose] public section
namespace EH26.Frame.Records74
open Std Trajectory Cert50 Truth67 Linear Run70 Cert64 Test69 Wire72
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
variable {A B : Type} {a k d c : Nat} [DecidableEq A] [DecidableEq B]

/-! ### The two edges with an opaque pass -/

section edges
variable (l : Block k d) (C : Syntax60.Cert A B) (z : Round A B) (round : C.l = z)
  (code : B → Fin c) (rows : Slots68.Rows c a) (V : B → List (Expr a))

include round in
theorem answer_tests (f : Term → Term) (q : Top a A) (T : Tests) (ready : Ready q T)
    (terms : ∀ n, Lead52.termsAt T n = (Lead52.termsAt C.tests n).map f) :
    edge l (Slots68.menu C code rows (incoming f q z V C.tests)) q C = true ∧
    Marks68.check C (Slots68.menu C code rows (incoming f q z V C.tests)) q.chain = true := by
  subst z
  exact edge_ok l C _ f q V T ready terms rfl

include round in
theorem after_tests (D : Syntax60.Cert A A) (sane : Sane D C.tests) (u : Menu A a)
    (q : Chain A) (out : ∀ cs, Marks68.previous q cs = (D.recipe.table cs).map Prod.fst) :
    let m := Slots68.menu C code rows
      (table z.prior u.common (patch z u V) (lookup D) z.new C.tests)
    Seed69.checkRows C l m u D.recipe (C.tests.map Prod.fst) = true ∧
    Marks68.check C m q = true := by
  subst z
  refine ⟨seeds l _ _ C _ (lookup_clean sane) u D.recipe _ rfl (patch_canonical _ u V)
    (lookup_table sane),signs _ _ _ C _ (lookup_clean sane) _ rfl ?_⟩
  intro cs
  rw [out,lookup_table sane,List.map_map]
  rfl
end edges

/-! ### Filling a stage -/

def encode (z : Round A B) (os : Observations B a) : Observations Nat a :=
  os.map fun p => (p.1.map z.new.idxOf,p.2)

def observe (v : Input a) (z : Round A B) (os : Observations B a) : Input a :=
  { v with observations := encode z os }

omit [DecidableEq A] in
theorem obs_encode (v : Input a) (z : Round A B) (os : Observations B a) :
    (observe v z os).obs z = os := by
  simp only [Input.obs,observe,encode,List.map_map]
  conv => rhs; rw [← List.map_id os]
  apply List.map_congr_left
  intro p _
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,List.map_map,id]
  conv => rhs; rw [← List.map_id p.1]
  exact List.map_congr_left fun b _ => by simp [Word53.lookup (z.allB b)]

variable (b : Base) (s : Schedule A) (z : Round A B) (v : Stage a) (T : Tests)
local notation "C" => Table66.pass s z v.ans v.row.step T

def privateStatic (w : Private a) : Prop :=
  let W := Aux71.sweep C w.back w.width
  Fixed67.checked s W w.ans w.row.step (C).tests = true ∧ W.new.length ≤ b.alphabet ∧
    Fixed70.shape (Table66.raw s W w.ans w.row.step (C).tests) (Last70.menu W w.row) = true

/-- The finite checks which mention neither neighbouring stage. -/
def Static : Prop :=
  (∀ w, v.aux = some w → privateStatic b s z v T w) ∧
  Table66.checked s z v.ans v.row.step T = true ∧ v.row.step.alphabet ≤ b.alphabet ∧
  Shape68.check (C) (code z) (v.row.rows z.new.length) = true

/-- Observations of the private sweep. All its words are canonical. -/
def before (q : Top a A) (w : Private a) : Private a :=
  let W := Aux71.sweep C w.back w.width
  let D := Table66.raw s W w.ans w.row.step (C).tests
  { w with row := observe w.row W (incoming id q W (fun _ => []) (Fixed70.front D).tests) }

/-- Observations of the answer, from the sweep or from the preceding stage. -/
def seen (q : Top a A) (V : B → List (Expr a)) : Observations B a :=
  match v.aux with
  | none => incoming (Subst.term Subst.shift) q z V (C).tests
  | some w =>
    let W := Aux71.sweep C w.back w.width
    let u := Last70.menu W (before s z v T q w).row
    table z.prior u.common (patch z u V)
      (lookup (Table66.raw s W w.ans w.row.step (C).tests)) z.new (C).tests

def fill (q : Top a A) (V : B → List (Expr a)) : Stage a :=
  { row := observe v.row z (seen s z v T q V), ans := v.ans,
    aux := v.aux.map (before s z v T q) }

theorem fill_lower (q : Top a A) (V : B → List (Expr a)) :
    Run72.lower s z (fill s z v T q V) T = Run72.lower s z v T := by
  cases e : v.aux <;> simp only [Run72.lower,fill,e,Option.map,observe,before,Pair72.lower]

theorem shifted (T : Tests) (n : Nat) : Lead52.termsAt (Boundary60.lower T) n =
    (Lead52.termsAt T n).map (Subst.term Subst.shift) := by
  simp only [Lead52.termsAt,Boundary60.lower,List.filter_map,List.map_map]
  rfl

variable (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (l : Block b.rows b.cols)
  (q : Output b.alphabet a A)

theorem push71 (v : Input a) (ans : Answer)
    (ok : Pass69.localOK s z ans v.step T b (v.rows z.new.length) (v.obs z)
      (Table66.pass s z ans v.step T) q.top.chain = true)
    (seed : edge l (Slots68.menu (Table66.pass s z ans v.step T) (code z)
      (v.rows z.new.length) (v.obs z)) q.top (Table66.pass s z ans v.step T) = true) :
    ∃ prev parts, Run71.push O b l s z v ans T q = some
      ⟨.answer prev v.step (Table66.pass s z ans v.step T) (decode z) (code z)
        (v.rows z.new.length) (v.obs z),parts⟩ :=
  ⟨_,_,if_pos (by rw [ok,seed]; rfl)⟩

theorem push72 (v : Input a) (ans : Answer) (back : Bool) (k : Nat) (w : Input a) (d : Answer)
    (one : Fixed72.localOK s (Aux71.sweep (Table66.pass s z ans v.step T) back k) d w.step
      (Table66.pass s z ans v.step T).tests b
      (Last70.menu (Aux71.sweep (Table66.pass s z ans v.step T) back k) w) q.top.chain = true)
    (two : edge l (Last70.menu (Aux71.sweep (Table66.pass s z ans v.step T) back k) w) q.top
      (Fixed70.front (Table66.raw s (Aux71.sweep (Table66.pass s z ans v.step T) back k) d w.step
        (Table66.pass s z ans v.step T).tests)) = true)
    (three : Pass69.localOK s z ans v.step T b (v.rows z.new.length) (v.obs z)
      (Table66.pass s z ans v.step T)
      (Fixed70.push s (Aux71.sweep (Table66.pass s z ans v.step T) back k) d w.step
        (Table66.pass s z ans v.step T).tests q.top.chain) = true)
    (four : Seed69.checkRows (Table66.pass s z ans v.step T) l
      (Slots68.menu (Table66.pass s z ans v.step T) (code z) (v.rows z.new.length) (v.obs z))
      (Last70.menu (Aux71.sweep (Table66.pass s z ans v.step T) back k) w)
      (Table66.raw s (Aux71.sweep (Table66.pass s z ans v.step T) back k) d w.step
        (Table66.pass s z ans v.step T).tests).recipe
      ((Table66.pass s z ans v.step T).tests.map Prod.fst) = true) :
    ∃ prev parts, Pair72.push O b l s z v ans T back k w d q = some
      ⟨.answer prev v.step (Table66.pass s z ans v.step T) (decode z) (code z)
        (v.rows z.new.length) (v.obs z),parts⟩ :=
  ⟨_,_,if_pos (by rw [one,two,three,four]; rfl)⟩

/-- Whatever the columns at noncanonical records, the filled stage passes
every sign and seed test at each of its edges. -/
theorem push_ok (ready : Ready q.top (Run72.lower s z v T)) (ok : Static b s z v T)
    (V : B → List (Expr a)) :
    ∃ out, Run72.push O b l s z (fill s z v T q.top V) T q = some out ∧ Ready out.top T := by
  obtain ⟨aux,check,size,shape⟩ := ok
  have made := obs_encode v.row z (seen s z v T q.top V)
  cases e : v.aux with
  | none =>
    simp only [Run72.lower,e] at ready
    have test := answer_tests l (C) z rfl (code z) (v.row.rows z.new.length) V
      (Subst.term Subst.shift) q.top _ ready (shifted _)
    have here : seen s z v T q.top V =
        incoming (Subst.term Subst.shift) q.top z V (C).tests := by simp only [seen,e]
    rw [← here,← made] at test
    simp only [Run72.push,fill,e,Option.map]
    obtain ⟨prev,parts,run⟩ := push71 b s z T O l q (observe v.row z (seen s z v T q.top V)) v.ans
      (by
        simp only [Pass69.localOK,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨⟨check,size⟩,shape⟩,test.2⟩)
      test.1
    exact ⟨_,run,pass_sane s z v.ans v.row.step T⟩
  | some w =>
    obtain ⟨fixed,small,wide⟩ := aux w e
    simp only [Run72.lower,e,Pair72.lower] at ready
    let W := Aux71.sweep C w.back w.width
    let D := Table66.raw s W w.ans w.row.step (C).tests
    let w' := before s z v T q.top w
    have obs : (Last70.menu W w'.row).observations =
        incoming id q.top W (fun _ => []) (Fixed70.front D).tests := obs_encode w.row W _
    have first := edge_ok l (Fixed70.front D) (Last70.menu W w'.row) id q.top (fun _ => []) _
      ready (fun n => by rw [Fixed70.tests,List.map_id]) obs
    have last := after_tests l (C) z rfl (code z) (v.row.rows z.new.length) V D
      (raw_sane s W w.ans w.row.step (C).tests) (Last70.menu W w'.row)
      (Fixed70.push s W w.ans w'.row.step (C).tests q.top.chain) (fun _ => rfl)
    have here : seen s z v T q.top V = table z.prior (Last70.menu W w'.row).common
        (patch z (Last70.menu W w'.row) V) (lookup D) z.new (C).tests := by simp only [seen,e]; rfl
    dsimp only at last
    rw [← here,← made] at last
    simp only [Run72.push,fill,e,Option.map]
    obtain ⟨prev,parts,run⟩ := push72 b s z T O l q (observe v.row z (seen s z v T q.top V)) v.ans
      w.back w.width w'.row w.ans
      (by
        simp only [Fixed72.localOK,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨⟨fixed,small⟩,wide⟩,first.2⟩)
      first.1
      (by
        simp only [Pass69.localOK,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨⟨check,size⟩,shape⟩,last.2⟩)
      last.1
    exact ⟨_,run,pass_sane s z v.ans v.row.step T⟩

end EH26.Frame.Records74
