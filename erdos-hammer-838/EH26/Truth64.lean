module

public import EH26.Search57Menu
public import EH26.Symbols61

/-! Compile local rational columns to ranked truth tables.

Plan for the word lemma:
* Enumerate a pattern's symbols in descending order. Combine its columns
  with the integer query before clearing denominators, separately at each
  symbol. The resulting scalar list has the sign of the formal dot product.
* Identify the local columns with the observations and targets selected
  by Word53, allowing a different physical rank embedding at each occurrence.
  This step is an equality of entries and signs, independent of linear tests.
* Use Search57's menu and program inductions (including bound ranks) to
  transport acceptance. For a generated pass the remaining work is to
  verify the entry equalities from the pattern generator, and separately
  compile the auxiliary check, subselection and stability conditions.
-/

@[expose] public section
namespace EH26.Frame.Truth64
open Std Lean.Grind Sweep.Flags Describe60 Search57 Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat
open scoped Classical
variable {k d : Nat} {J C : Type} (l : Block k d) (x : Matrix R k d)
  (h : Independent x l)

abbrev Column := Sweep.Flags.Col J (Fin l.length)

def terms (js : List J) (u : Column (J:=J) l) : List Term :=
  js.map fun j => (linear l (u j) l.length).1

theorem below_iff (js : List J) (u : Column (J:=J) l) :
    below ((terms l js u).map (Term.eval (ops R) (envM x))) ↔
    (direction l x h).leading u js = some false := by
  induction js with
  | nil => simp [terms,below,Directions.leading]
  | cons j js ih =>
    rw [show terms l (j::js) u = _ :: terms l js u from rfl,
      List.map_cons,below,linear_eq,ih,Directions.leading]
    let a := value x l (u j)
    let b := cast (linear l (u j) l.length).2
    have hb : 0 < b := linear_pos ..
    change a * b < 0 ∨ (a * b = 0 ∧ _) ↔ (sgn a).or _ = _
    rcases LinearOrder.trichotomy a 0 with lt|eq|gt
    · have neg := OrderedRing.mul_lt_mul_of_pos_right lt hb
      rw [Semiring.zero_mul] at neg
      simp [sgn_neg lt,neg]
    · simp [eq,Semiring.zero_mul,sgn,Preorder.lt_irrefl]
    · have pos := R.mul_pos gt hb
      simp [sgn_pos gt,Preorder.ne_of_gt pos,
        show ¬ a * b < 0 by grind]

theorem row_iff (js : List J) (rankAt : J → Nat)
    (ordered : js.Pairwise fun i j => rankAt j < rankAt i)
    (gs : List (Column (J:=J) l)) (p : Linear.Row) :
    below ((terms l js (Pivot54.combine gs p)).map (Term.eval (ops R) (envM x))) ↔
    Linear.dot p (gs.map (symbols (basis x l h) rankAt js ordered).value) < 0 := by
  let s := (symbols (basis x l h) rankAt js ordered).side gs
  rw [below_iff l x h]
  exact (s.negative _ (Pivot54.member gs p)).trans (by
    rw [s.combine_eq gs (fun _ m => .gen m) p]; rfl)

/-- One pattern at one key. Missing group coordinates may use zero columns. -/
structure Packet (J : Type) where
  keys : List J
  sign : Term → Sweep.Scalar.Field.Sign
  observation : Term → Column (J:=J) l
  target : Nat → Column (J:=J) l

variable (a : Packet l J) (q : Code)

def columns (n : Nat) :=
  q.observations.map a.observation ++ Valued.targets a.target 0 n

def compile : Coefficients :=
  ⟨a.sign,fun p => terms l a.keys (Pivot54.combine (columns l a q p.length) p)⟩

variable (w : Slate C (Formal Nat R)) (T : Tests) (u : Valued.Indexed.Key Unit)
  (is : List (Fin w.report.colors.length))

noncomputable def address (t : Term) :=
  Word53.address T w.report (Word53.cover is,Word53.specialize u is t)

/-- A coordinate witness. The rank map need only be ordered on this packet.
There is no hypothesis about the truth of any comparison or sentence. -/
structure Reads : Prop where
  signs : ∀ t, a.sign t = (address w T u is t).1
  entries : ∃ r : J → Nat, ∃ ord : a.keys.Pairwise fun i j => r j < r i,
    let read := (symbols (basis x l h) r a.keys ord).value
    (∀ t ∈ q.observations, read (a.observation t) =
      Word53.fetch w.vector (address w T u is t).2) ∧
    (∀ j, read (a.target j) = Word53.fetch w.vector (Word53.env w.report u is j))

theorem answer (ok : Reads l x h a q w T u is) (p : Linear.Row) :
    below (((compile l a q).values p).map (Term.eval (ops R) (envM x))) ↔
    (Word53.table T w.report u is q).answers p = true := by
  obtain ⟨r,ord,obs,target⟩ := ok.entries
  let read := (symbols (basis x l h) r a.keys ord).value
  have same (i n : Nat) :
      (Valued.targets a.target i n).map read =
      (Valued.targets (Word53.env w.report u is) i n).map (Word53.fetch w.vector) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Valued.targets,Valued.targets,List.map_cons,List.map_cons,ih,List.cons.injEq]; exact ⟨target _,rfl⟩
  let adds := q.observations.map (fun t => (address w T u is t).2) ++
    Valued.targets (Word53.env w.report u is) 0 p.length
  have eq : (columns l a q p.length).map read = adds.map (Word53.fetch w.vector) := by
    unfold columns adds
    rw [List.map_append,List.map_append,same,List.map_map,List.map_map]
    exact congrArg (· ++ _) (List.map_congr_left obs)
  change below ((terms l a.keys (Pivot54.combine (columns l a q p.length) p)).map _) ↔
    decide (w.report.linear (Word53.combine adds p)) = true
  rw [decide_eq_true_eq,row_iff l x h _ r ord,eq]
  change _ ↔ Linear.dot (Word53.combine adds p) w.vector < 0
  rw [Word53.combined]

theorem menu (ok : Reads l x h a q w T u is) (m : Valued.Menu Bool) :
    (compile l a q).Matches (envM x) (Word53.table T w.report u is q) m := by
  induction m with
  | leaf => trivial
  | signAt t f ih => exact ⟨ok.signs t,ih _⟩
  | query p y n ih jh => exact ⟨answer l x h a q w T u is ok p,ih,jh⟩

theorem atom (ok : Reads l x h a q w T u is) :
    ((compile l a q).test q.menu).holds (ops R) (envM x) ↔
    tests (Word53.table T w.report) u is q :=
  Coefficients.test_iff _ _ _ _ (menu l x h a q w T u is ok _)

abbrev Packets (J C : Type) :=
  Valued.Indexed.Key Unit → Code → Valued.Indexed.Flat.Pattern C → Packet l J

variable (f : Packets l J C) (cs : Sweep.Enum C) (p : Search57.Program (Guard C))

def lookups : Atoms C := atoms fun u q b => compile l (f u q b) q

def Covered := Uses (fun u m q => ∀ is : List (Fin w.report.colors.length),
  is.length = m → ∀ b ∈ patterns cs m, Occurs b w.report.colors.get is →
  Reads l x h (f u q b) q w T u is) p

theorem local_iff (ok : Covered l x h w T f cs p) :
    Search57.Local cs (envM x) (lookups l f) w.report T p := by
  induction p with
  | literal | guard => trivial
  | atom u is q =>
    exact fun xs len b mem occ => atom l x h _ q w T u xs (ok xs len b mem occ)
  | neg _ ih | block _ _ ih => exact ih ok
  | both _ _ ih jh => exact ⟨ih ok.1,jh ok.2⟩

theorem word_iff (ok : Covered l x h w T f cs p)
    (q : Rank54.Program C) (eq : Search57.erase p = q.compile ()) :
    (∀ i, run cs (oracle (lookups l f)) (envM x) w.report.colors.get p (fun _ => i)) ↔
    Rank54.word T q w.report :=
  report_iff _ _ _ _ _ _ (local_iff l x h w T f cs p ok) q eq

end EH26.Frame.Truth64
