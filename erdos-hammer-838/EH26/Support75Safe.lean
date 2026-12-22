module

public import EH26.Aux71Pass
public import EH26.Fixed67
public import EH26.Support75Sweep

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Valued EH26.Trajectory EH26.Frame

variable {A A' B : Type}

/-! Executable read checks. `ok d j` allows column j at tape depth d;
the first n depths are binders. -/

def termOK (ok : Nat → Nat → Bool) (n : Nat) : Term → Bool
  | .int _ => true
  | .var d _ j => decide (d < n) || ok (d-n) j
  | .add a b | .mul a b => termOK ok n a && termOK ok n b

def sentOK (ok : Nat → Nat → Bool) : Nat → Sentence → Bool
  | _, .truth _ => true
  | n, .equal a b | n, .less a b => termOK ok n a && termOK ok n b
  | n, .neg p => sentOK ok n p
  | n, .both p q => sentOK ok n p && sentOK ok n q
  | n, .ex _ _ p => sentOK ok (n+1) p

abbrev Okay (ok : Nat → Nat → Bool) (d j : Nat) : Prop := ok d j = true

theorem termOK_in {ok : Nat → Nat → Bool} {n : Nat} {t : Term} (h : termOK ok n t = true) :
    TermIn (deep n (Cells (Okay ok))) t := by
  induction t with
  | int => trivial
  | var d i j =>
    intro le
    simp only [termOK,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · exact h
  | add a b ha hb | mul a b ha hb =>
    simp only [termOK,Bool.and_eq_true] at h
    exact ⟨ha h.1,hb h.2⟩

theorem sentOK_in {ok : Nat → Nat → Bool} {n : Nat} {p : Sentence} (h : sentOK ok n p = true) :
    SentIn (deep n (Cells (Okay ok))) p := by
  induction p generalizing n with
  | truth => trivial
  | equal a b | less a b =>
    simp only [sentOK,Bool.and_eq_true] at h
    exact ⟨termOK_in h.1,termOK_in h.2⟩
  | neg p ih => exact ih h
  | both p q ih jh =>
    simp only [sentOK,Bool.and_eq_true] at h
    exact ⟨ih h.1,jh h.2⟩
  | ex _ _ p ih =>
    show SentIn (deep 1 (deep n _)) p
    rw [deep_deep]
    exact ih h

/-- Every cell an answer can make a stage read: its sentences below
their binders, its terms, its reference columns (with 0 for missing
entries) and its shared prefix. -/
def answerOK (ok : Nat → Nat → Bool) (a : Cert64.Answer) : Bool :=
  (a.scalar :: a.matrix).all (sentOK ok (a.dimension+1)) &&
  a.basis.all (sentOK ok 1) &&
  sentOK ok a.dimension a.first && sentOK ok a.dimension a.region &&
  a.terms.all (termOK ok (a.dimension + (a.matrix.length+1) + a.basis.length)) &&
  ok 0 0 && a.colors.all (fun c => c.sharedRef.all (ok 0) && c.localRef.all (ok 0)) &&
  (List.range a.width).all (ok 0)

theorem getD_ok {ok : Nat → Nat → Bool} (l : List Nat) (i : Nat) (hl : ∀ x ∈ l, ok 0 x = true)
    (h0 : ok 0 0 = true) : ok 0 (l[i]?.getD 0) = true := by
  cases e : l[i]? with
  | none => exact h0
  | some x => exact hl x (List.mem_of_getElem? e)

/-- The read check gives the certificate condition of `Support75.Reads`. -/
theorem reads_raw [DecidableEq B] (s : Schedule A) (l : Round A B) (a : Cert64.Answer)
    (p : Cert64.Step) (T : Cert50.Tests) {ok : Nat → Nat → Bool} (h : answerOK ok a = true)
    (ht : ∀ x y, (x,y) ∈ Place49.cells s → ok (x+1) y = true) :
    Reads (Table66.raw s l a p T) (Okay ok) a.width := by
  simp only [answerOK,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm,hb⟩,hf⟩,hr⟩,htm⟩,h0⟩,hc⟩,hw⟩ := h
  refine ⟨fun i => sentOK_in (hm _ (List.get_mem _ _)),fun i => sentOK_in (hb _ (List.get_mem _ _)),
    fun b => ?_,fun t m => termOK_in (htm t m),fun b sh i => ?_,
    fun j lt => hw j (List.mem_range.mpr lt),ht⟩
  · show SentIn _ (if b then a.first else a.region)
    split
    · exact sentOK_in hf
    · exact sentOK_in hr
  · show ok 0 (((if sh then (Table66.color a l.new.idxOf b).sharedRef
      else (Table66.color a l.new.idxOf b).localRef))[i]?.getD 0) = true
    unfold Table66.color
    cases e : a.colors[l.new.idxOf b]? with
    | none =>
      show ok 0 ((if sh then ([] : List Nat) else [])[i]?.getD 0) = true
      split <;> exact h0
    | some c =>
      have hc := hc c (List.mem_of_getElem? e)
      simp only [Option.getD_some]
      split
      · exact getD_ok _ _ hc.1 h0
      · exact getD_ok _ _ hc.2 h0

theorem supported_of {s : Schedule A} {t : Term}
    (h : TermIn (Cells fun d j => (d,j) ∈ Place49.cells s) t) : Fixed67.supported s t = true := by
  induction t with
  | int => rfl
  | var d i j => simpa [Fixed67.supported] using! h
  | add a b ha hb | mul a b ha hb =>
    simp only [Fixed67.supported,Bool.and_eq_true]
    exact ⟨ha h.1,hb h.2⟩

/-- Cells of `.play s l`, as a Bool rule. -/
def onPlay (s : Schedule A) (l : Round A A') (d j : Nat) : Bool :=
  decide ((d,j) ∈ Place49.cells (.play s l))

theorem onPlay_tape (s : Schedule A) (l : Round A A') (x y : Nat) (m : (x,y) ∈ Place49.cells s) :
    onPlay s l (x+1) y = true := by
  unfold onPlay
  refine decide_eq_true ?_
  rw [Place49.cells]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),m,rfl⟩)

/-- **Tests of a pass.** If the stage answer reads only cells of
`.play s l`, every test of the pass is supported there. -/
theorem pass_supported [DecidableEq B] (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
    (p : Cert64.Step) (T : Cert50.Tests) (l : Round A A') (h : answerOK (onPlay s l) ans = true) :
    ∀ q ∈ (Table66.pass s z ans p T).tests, Fixed67.supported (.play s l) q.2 = true := by
  intro q m
  apply supported_of
  exact (compiled_tests (reads_raw s z ans p T h (onPlay_tape s l)) q m).mono
    fun _ _ _ k => of_decide_eq_true k

/-- **`Fixed67.safe` for a generated sweep.** Any certificate built on a
round l from the tests of a pass satisfies `safe` once the stage answer
reads only cells of `.play s l`. -/
theorem safe_raw [DecidableEq A'] [DecidableEq B] (s : Schedule A) (z : Round A B)
    (ans : Cert64.Answer) (p : Cert64.Step) (T : Cert50.Tests) (l : Round A A')
    (d : Cert64.Answer) (q : Cert64.Step) (h : answerOK (onPlay s l) ans = true) :
    Fixed67.safe (Table66.raw s l d q (Table66.pass s z ans p T).tests) = true :=
  List.all_eq_true.mpr (pass_supported s z ans p T l h)

/-- The rule for the private sweep of width k: column j < k of the
current row, and the cells of the schedule below it. -/
def onSweep (s : Schedule A) (k : Nat) : Nat → Nat → Bool
  | 0, j => decide (j < k)
  | d+1, j => decide ((d,j) ∈ Place49.cells s)

theorem onSweep_eq (s : Schedule A) (l : Round A A') : onSweep s l.width = onPlay s l := by
  funext d j
  cases d with
  | zero => simp [onSweep,onPlay,Place49.cells]
  | succ d =>
    simp only [onSweep,onPlay,Place49.cells,List.mem_append,List.mem_map,List.mem_range]
    apply decide_eq_decide.mpr
    constructor
    · exact fun m => .inr ⟨(d,j),m,rfl⟩
    · rintro (⟨_,_,e⟩ | ⟨⟨x,y⟩,m,e⟩)
      · cases e
      · cases e
        exact m

variable [DecidableEq A] [DecidableEq B]

/-- **`Fixed67.safe` for `Pair72`.** The private sweep `W` of width k
after the pass `C` keeps C's tests on existing cells whenever the stage
answer reads only columns below k of the current row and earlier cells. -/
theorem safe_pair (s : Schedule A) (z : Round A B) (ans : Cert64.Answer) (p : Cert64.Step)
    (T : Cert50.Tests) (back : Bool) (k : Nat) (d : Cert64.Answer) (q : Cert64.Step)
    (h : answerOK (onSweep s k) ans = true) :
    Fixed67.safe (Table66.raw s (Aux71.sweep (Table66.pass s z ans p T) back k) d q
      (Table66.pass s z ans p T).tests) = true := by
  apply safe_raw
  rw [← onSweep_eq]
  exact h

end EH26.Support75
