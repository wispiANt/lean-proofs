module

public import EH26.Fixed80
public import EH26.Pass74
public import EH26.Unscaled80

/-! The packet answer of a private sweep, written from an actual
frame. Its matrix entries are used as stored, so the coordinates, coefficients
and races are the unnormalized ones of `Unscaled80`. -/

@[expose] public section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Private80
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Lead52 Cert64
open Option50 (Polys)
open Unscaled80 (poly coords columns entry)
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  (D : Ready P) (a : Entries (Group P.N.F)) (m : Nat)

theorem value_eq {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] [Lean.Grind.OrderedRing K] (x : K) :
    Valued.value (Natural.value K) x = val x := by
  unfold Valued.value
  split
  · subst_vars
    unfold val
    rw [dif_neg (by grind),dif_neg (by grind)]
  · rfl

def old : Step := ⟨0,a.common.length,m,[],.inr ⟨0,.pure (.truth true),[],[]⟩⟩

/-- Only the layout matters. A private sweep has no cells and no references. -/
def frame (_D : Ready P) : Syntax60.Cert A B :=
  Encode74.model s l T (Encode74.clip (fun _ _ _ => 0) 0) (fun _ : Fin P.m => .truth true)
    (fun _ : Fin 0 => .truth true) (fun _ => .truth true) [] (old a m) 0 P.layout

def base : Table64.Basis (frame a m D) where
  degree := Table65.bound T
  pos := by
    obtain ⟨j,_⟩ := Place49.unit s l (Table65.bound T)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dim := Winner74.dim_pos D
  size := rfl
  terms i := congrFun P.code i

def codes : Polys P := Table64.polys (frame a m D) (base D a m)
def signs : List Field.Sign := (codes D a m).map fun q => sign (poly D q)
def block : Nat := Fill62.block (Table64.prepare (frame a m D) (base D a m))
def wide : Nat := a.common.length + (0 + (codes D a m).length)
def visit (i : Index) : Index := D.blocks.plan.visit (direction l.back i)

/-- New common values are coefficient values. New local values are the
coordinates of the site in the basis of its own record. -/
def store : Entries (Group P.N.F) where
  common := a.common ++ (codes D a m).map fun q => val (poly D q)
  site i :=
    let x := a.site i ++ Cert50.vector fun j =>
      val (coords D (Profile50.colors D i) (visit D i) j)
    x ++ List.replicate (block D a m - x.length) 0

theorem fits {cs : List B} {t : Term} (h : t ∈ termsAt T cs.length) :
    degree t ≤ Table65.bound T := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact Table65.bounded T p (List.mem_filter.mp hp).1

variable (n : List B → Nat) (props : List B → Term → Nat)
local notation "nm" => l.new.idxOf
local notation "S" => Pass74.selected (frame a m D) (base D a m) nm (Table66.prefixOf l.new) n (signs D a m)
local notation "Lₛ" => Pass74.basis (frame a m D) (base D a m) nm (Table66.prefixOf l.new) n (signs D a m)

def gen : Syntax60.Cert A B := Pass74.gen (frame a m D) (base D a m) nm
  (Table66.prefixOf l.new) n (signs D a m) props

def code (cs : List B) (t : Term) := Table64.codes (frame a m D) cs (base D a m) t

def chart (cs : List B) (t : Term) : Coeff55.Data (fun r => P.layout.dim (cs.get r)) :=
  Table64.data S cs Lₛ t

theorem names (b : B) : (fun i => l.new[i]?.getD l.dummy) (nm b) = b := by
  simp [Word53.lookup (l.allB b)]

theorem sign_ok (q : Lead52.Code P) (mem : q ∈ codes D a m) :
    Table65.target (frame a m D) nm (codes D a m) (signs D a m) q = sign (poly D q) :=
  Table65.target_ok (frame a m D) nm (entry D) (fun i => l.new[i]?.getD l.dummy)
    (names (l:=l)) _ q mem

theorem label (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length)
    (j : Key fun r => P.layout.dim (cs.get r)) :
    (chart D a m n cs t).label j = sign (poly D (code D a m cs t j)) :=
  sign_ok D a m _ (List.mem_of_getElem?
    (Table64.cover (frame a m D) cs (base D a m) t h j))

section entries
variable (size : ∀ i, (a.site i).length = m)
include size

theorem width (i : Index) : ((store D a m).site i).length = block D a m := by
  have le := Fill62.bound (frame a m D) (Profile50.colors D i)
  have fit : m + P.layout.dim (Profile50.colors D i) ≤ block D a m := by
    change m + _ ≤ m + _ + _
    exact Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_add_right _ _)
  simp only [store,List.length_append,List.length_replicate,size,Cert50.vector,List.length_map,
    List.length_finRange]
  omega

theorem site_get (i : Index) (b : B) (e : Profile50.colors D i = b)
    (j : Fin (P.layout.dim b)) :
    ((store D a m).site i)[m+j.val]? = some (val (coords D b (visit D i) j)) := by
  subst e
  simp only [store]
  rw [List.append_assoc,List.getElem?_append_right (by rw [size]; omega),size,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simp [Cert50.vector])]
  simp [Cert50.vector]

theorem reads (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) (x : Selection D cs)
    (ts : Tests) (τ : Index → Tape P.N.F) :
    Coeff55.ReadsAt (chart D a m n cs t) (wide D a m) (Natural.value P.N.F)
      (Forward56.identityHom (Group P.N.F)) (poly D ∘ code D a m cs t)
      (columns D cs.get (pick cs x))
      (Cert50.selected ts (Profile50.colors D) τ (store D a m) x.val) := by
  refine ⟨?_,label D a m n cs t h,?_,?_⟩
  · simp [Cert50.selected,store,wide]
  · intro j _
    have hit := Table64.cover (frame a m D) cs (base D a m) t h j
    change ((store D a m).common)[a.common.length + (0 + _)]? = _
    simp only [store]
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Nat.zero_add,
      List.getElem?_map]
    exact congrArg (Option.map fun q => val (poly D q)) hit
  · intro r j
    have atR : x.val[r.val]? = some (atRole cs x r) := by
      simp [atRole,show r.val < x.val.length by rw [Lead52.len]; exact r.isLt]
    simp only [Cert50.selected,List.flatMap_map]
    exact flat_read (store D a m).site _ (width D a m size) _ atR
      (site_get D a m size _ _ (Lead52.label cs x r) j)

end entries

/-- The value of one test on one selection. -/
def mark (t : Term) (xs : List Index) : Field.Sign × Group P.N.F :=
  let z := t.eval (ops P.N.F) (Trajectory.read (xs.map (active D)))
  (sign z,Valued.value (Natural.value P.N.F) z)

/-- The row at an index passes on every word of its color pattern and
returns the sign and the value of the test. -/
def Passes (cs : List B) (t : Term) (i : Nat) : Prop :=
  i < max 1 (Winner74.live (chart D a m n cs t)).length ∧ ∀ x : Selection D cs,
    (∀ ts τ, Coeff55.accept (chart D a m n cs t) (List.finRange cs.length) (wide D a m)
      (Table64.choose (chart D a m n cs t) i)
      (Cert50.selected ts (Profile50.colors D) τ (store D a m) x.val).report) ∧
    let row := Coeff55.entry (chart D a m n cs t) (List.finRange cs.length) (wide D a m)
      (Table64.choose (chart D a m n cs t) i)
    (row.1,root (Natural.divisible P.N.iv)
      ((store D a m).common ++ x.val.flatMap (store D a m).site) row.2) = mark D t x.val

theorem realize (size : ∀ i, (a.site i).length = m) (typed : ∀ i, Typed (.play s l) (v i))
    (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) : ∃ i, Passes D a m n cs t i := by
  obtain ⟨xs₀,inc₀,eq₀⟩ := Index.word (Profile50.painted D) cs
  have valid : Model56.Valid P cs.get t (code D a m cs t) :=
    Table64.valid (frame a m D) cs (base D a m) t (fits h)
  let start := Table64.start (frame a m D) cs (base D a m)
  obtain ⟨expand,result⟩ := Unscaled80.leading D cs.get typed t valid start (pick cs ⟨xs₀,inc₀,eq₀⟩)
  let rs := List.finRange cs.length
  let b := chart D a m n cs t
  have link (x : Selection D cs) (ts) (τ) := reads D a m n size cs t h x ts τ
  have pick_ok : ∃ i, i < max 1 (Winner74.live b).length ∧ ∀ x : Selection D cs, ∀ ts τ,
      Coeff55.accept b rs (wide D a m) (Table64.choose b i)
        (Cert50.selected ts (Profile50.colors D) τ (store D a m) x.val).report := by
    rcases result with zero|⟨k,live,win⟩
    · have emp : Winner74.live b = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _
        have : b.label j = .zero := (label D a m n cs t h j).trans ((Coeff55.sign_zero _).mpr (zero j))
        simp [this]
      obtain ⟨all,eq⟩ := Winner74.choose_nil b 0 emp
      refine ⟨0,by omega,fun x ts τ r hr => ?_⟩
      rw [eq] at hr
      simp [Coeff55.races] at hr
    · have nz : b.label k ≠ .zero := by
        rw [label D a m n cs t h k]
        exact mt (Coeff55.sign_zero _).mp live
      obtain ⟨i,hi,at_i⟩ := List.mem_iff_getElem.mp
        (List.mem_filter.mpr ⟨b.full k,decide_eq_true nz⟩ : k ∈ Winner74.live b)
      obtain ⟨nz',eq⟩ := Winner74.choose_get b i (List.getElem?_eq_some_iff.mpr ⟨hi,at_i⟩)
      refine ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _),fun x ts τ => ?_⟩
      rw [eq]
      exact (Coeff55.race_iff rs (link x ts τ) k nz').mpr
        fun j ne nz => win (pick cs x) j ne nz
  obtain ⟨i,lt,ok⟩ := pick_ok
  refine ⟨i,lt,fun x => ⟨ok x,?_⟩⟩
  have eq := Coeff55.sound rs (link x [] (active D)) (Unscaled80.positive D cs.get (pick cs x))
    (Table64.choose b i) (ok x [] (active D)) (Natural.divisible P.N.iv)
  have eval : obs (tapes D cs.get) t (pick cs x) =
        t.eval (ops P.N.F) (Trajectory.read (x.val.map (active D))) := by
    unfold obs
    rw [tape_eq]
  simp only [Cert50.selected,List.flatMap_map] at eq
  dsimp only
  rw [mark,← eval,expand]
  exact eq

/-- A choice of indices for all tests. -/
def Good (index : List B → Term → Nat) : Prop :=
  ∀ cs t, t ∈ termsAt T cs.length → Passes D a m n cs t (index cs t)

theorem exists_index (size : ∀ i, (a.site i).length = m)
    (typed : ∀ i, Typed (.play s l) (v i)) : ∃ index, Good D a m n index := by
  have h (q : List B × Term) : ∃ i, q.2 ∈ termsAt T q.1.length → Passes D a m n q.1 q.2 i := by
    by_cases h : q.2 ∈ termsAt T q.1.length
    · obtain ⟨i,hi⟩ := realize D a m n size typed q.1 q.2 h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun k => absurd k h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  exact ⟨fun cs t => f (cs,t),fun cs t h => hf (cs,t) h⟩

omit [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F]
  [Lean.Grind.OrderedRing F] in
theorem data_slots [DecidableEq B] (E : Syntax60.Cert A B) (L : Table64.Basis E)
    (x y : Slots B) (q r : Rules B) (cs : List B) (t : Term) :
    Table64.data { E with slots := x, rules := q } cs ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩ t =
      Table64.data { E with slots := y, rules := r } cs ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩ t :=
  rfl

/-- The slot counts of a pass do not enter its coefficient rows. -/
theorem chart_slots (n' : List B → Nat) (cs : List B) (t : Term) :
    chart D a m n cs t = chart D a m n' cs t :=
  data_slots { Table64.prepare (frame a m D) (base D a m) with
    target := Table65.target (frame a m D) nm (codes D a m) (signs D a m) }
    ⟨(base D a m).degree,(base D a m).pos,(base D a m).dim,(base D a m).size,(base D a m).terms⟩
    _ _ _ _ cs t

theorem good_slots (n' : List B → Nat) (index : List B → Term → Nat)
    (h : Good D a m n index) : Good D a m n' index := by
  intro cs t ht
  have k := h cs t ht
  unfold Passes at k ⊢
  rw [chart_slots D a m n n'] at k
  exact k

/-! The stored answer and its reading. -/
section answer
variable (index : List B → Term → Nat) (ar : List Nat)

def answer : Answer :=
  Encode74.answer s l T (fun _ _ _ => 0) 0 (fun _ : Fin P.m => .truth true)
    (fun _ : Fin 0 => .truth true) (fun _ => .truth true) [] P.layout (Winner74.slot_pos D)
    0 0 (signs D a m) (Pass74.table l T index)

def step : Step := ⟨l.new.length,a.common.length,m,ar,.inl (answer D a m index)⟩

local notation "ans" => answer D a m index
local notation "p" => step D a m index ar
local notation "cnt" => Table66.count l ans nm
local notation "prop" => Table66.proposal ans T nm
local notation "raw" => Table66.raw s l ans p T

theorem source_eq : Table66.source s l ans p T nm = frame a m D :=
  Encode74.source_eq s l T (fun _ _ _ => 0) 0 _ _ _ [] p P.layout (Winner74.slot_pos D) 0 0
    (signs D a m) (Pass74.table l T index) (Winner74.dim_pos D) P.code

/-- The checker rebuilds exactly the pass of the frame. -/
theorem raw_eq : raw = gen D a m cnt prop :=
  (Pass74.raw_gen s l ans p T).trans
    (Pass74.gen_congr nm (Table66.prefixOf l.new) cnt (signs D a m) prop
      (L':=base D a m) (source_eq D a m index ar) rfl)

theorem agree (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :
    prop cs t = index cs t :=
  Pass74.read_index l ans T index rfl cs t h

variable {index} (good : Good D a m (Table66.count l (answer D a m index) l.new.idxOf) index)
include good

/-- The Boolean test of the reader accepts the answer. -/
theorem checked (nd : l.new.Nodup) : Table66.checked s l ans p T = true := by
  apply (Table66.checked_iff ..).mpr
  dsimp only
  rw [raw_eq]
  refine ⟨nd,rfl,List.length_map _,?_,?_,?_⟩
  · exact Encode74.shape s l T (fun _ _ _ => 0) 0 (fun _ : Fin P.m => .truth true)
      (fun _ : Fin 0 => .truth true) (fun _ => .truth true) [] P.layout (Winner74.slot_pos D)
      0 0 (signs D a m) (Pass74.table l T index) (Winner74.dim_pos D)
  · exact List.map_congr_left fun q hq => sign_ok D a m q hq
  · intro q hq
    obtain ⟨⟨r,t⟩,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hq
    have len : cs.length = r := by
      have aux : ∀ (n : Nat) (cs : List B), cs ∈ patterns l.new n → cs.length = n := by
        intro n
        induction n with
        | zero => intro cs h; cases List.mem_singleton.mp h; rfl
        | succ n ih =>
          intro cs h
          obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
          rw [List.length_cons,ih u hu]
      exact aux r cs hc
    have ht : t ∈ termsAt T cs.length :=
      List.mem_map.mpr ⟨(r,t),List.mem_filter.mpr ⟨hr,by simp [len]⟩,rfl⟩
    have ag := agree D a m index cs
    simp only [Table66.fits,Table66.index,Table66.row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · refine (Pass74.read_table l T index cs t ht).trans ?_
      exact List.map_congr_left fun u hu => (ag u hu).symm
    · refine decide_eq_true ?_
      rw [ag t ht]
      have wide : Table66.widthAt s l ans p T cs t =
          (Winner74.live (chart D a m cnt cs t)).length :=
        Pass74.live_congr nm (Table66.prefixOf l.new) cnt (signs D a m)
          (L':=base D a m) (source_eq D a m index ar) rfl cs t
      rw [wide]
      exact (good cs t ht).1

/-- Each stored row is the row chosen by the index. -/
theorem table_eq (cs : List B) : (raw).recipe.table cs = (termsAt T cs.length).map fun t =>
    Coeff55.entry (chart D a m cnt cs t) (List.finRange cs.length) (wide D a m)
      (Table64.choose (chart D a m cnt cs t) (index cs t)) := by
  rw [raw_eq]
  change (termsAt T cs.length).map _ = _
  refine List.map_congr_left fun t h => ?_
  refine (Table64.recipe_eq _ cs _ prop t).symm.trans ?_
  exact (Pass74.row_congr (rfl : chart D a m cnt cs t = chart D a m cnt cs t) rfl
    (agree D a m index cs t h) (List.finRange cs.length)).1

theorem races_eq (cs : List B) : (raw).races cs = (termsAt T cs.length).map fun t =>
    Coeff55.races (chart D a m cnt cs t) (List.finRange cs.length) (wide D a m)
      (Table64.choose (chart D a m cnt cs t) (index cs t)) := by
  rw [raw_eq]
  change (termsAt T cs.length).map _ = _
  refine List.map_congr_left fun t h => ?_
  refine (Table64.races_eq _ cs _ prop t).symm.trans ?_
  exact (Pass74.row_congr (rfl : chart D a m cnt cs t = chart D a m cnt cs t) rfl
    (agree D a m index cs t h) (List.finRange cs.length)).2

/-- The recipe recovers every test before the sweep. -/
theorem exact (size : ∀ i, (a.site i).length = m) :
    Exact P.N.iv (Profile50.colors D) (active D) T a (store D a m) (raw).recipe := by
  have co : (raw).recipe.oldCommon = a.common.length := rfl
  have lo : (raw).recipe.oldLocal = m := rfl
  refine ⟨?_,fun i => ?_,fun xs inc => ?_⟩
  · rw [co]
    exact List.take_left
  · rw [lo,← size i]
    simp only [store,List.append_assoc]
    exact List.take_left
  · let cs := xs.map (Profile50.colors D)
    let x : Selection D cs := ⟨xs,inc,rfl⟩
    have len : cs.length = xs.length := List.length_map _
    simp only [Recipe.fill,List.map_map,Function.comp_def,List.flatMap_map]
    change ((raw).recipe.table cs).map _ = _
    rw [table_eq D a m ar good cs,List.map_map]
    simp only [actual]
    rw [← len]
    change _ = (T.filter fun q => q.1 == cs.length).map _
    unfold termsAt
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    exact ((good cs q.2 (List.mem_map_of_mem hq)).2 x).2

/-- The strict comparisons hold on every selection. -/
theorem dominates (τ : Index → Tape P.N.F) (ts : Tests) (xs : List Index) (inc : Increasing xs) :
    (raw).check (Cert50.selected ts (Profile50.colors D) τ (store D a m) xs).report := by
  intro cs colors row mem race hr
  have eq : xs.map (Profile50.colors D) = cs := by
    simpa only [Slate.report,Cert50.selected,List.map_map,Function.comp_def] using colors.symm
  rw [races_eq D a m ar good cs] at mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  exact ((good cs t ht).2 ⟨xs,inc,eq⟩).1 ts τ race hr

end answer

end EH26.Frame.Private80
