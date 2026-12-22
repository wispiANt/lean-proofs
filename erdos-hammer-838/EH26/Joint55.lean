module

public import EH26.Gap45Ramsey
public import EH26.Group54

@[expose] public section
noncomputable section
namespace EH26.Frame.Joint55
open Lean.Grind Std Trajectory Gap45 Linear EH25.SweepOnline
open scoped Classical

/-! Transfer the entire finite diagram at once. The powers here
are powers of ordered additive groups, including groups without field
operations. The instances are scoped to this namespace. -/
section Power
open Trajectory.Ultra
variable {T G : Type} {U : Ultra T} [IntModule G]

scoped instance : Zero (U.Power G) := ⟨U.pack fun _ => 0⟩
scoped instance : Add (U.Power G) := ⟨binary (· + ·)⟩
scoped instance : Neg (U.Power G) := ⟨unary (- ·)⟩
scoped instance : Sub (U.Power G) := ⟨binary (· - ·)⟩
scoped instance : SMul Nat (U.Power G) := ⟨fun n => unary (n • ·)⟩
scoped instance : SMul Int (U.Power G) := ⟨fun n => unary (n • ·)⟩

scoped instance : IntModule (U.Power G) where
  add_zero a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => AddCommMonoid.add_zero _)
  add_comm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => AddCommMonoid.add_comm _ _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact pack_eq.mpr (U.all fun _ => AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    exact pack_eq.mpr (U.all fun _ => AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => IntModule.zero_zsmul _)
  one_zsmul a := by obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => IntModule.one_zsmul _)
  add_zsmul n m a := by
    obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul n a := by
    obtain ⟨x,rfl⟩ := rep a; exact pack_eq.mpr (U.all fun _ => IntModule.zsmul_natCast_eq_nsmul _ _)

theorem divisible (U : Ultra T) (h : Divisible G) : Divisible (U.Power G) := by
  intro n a
  obtain ⟨x,rfl⟩ := rep a
  obtain ⟨y,e⟩ := Classical.axiomOfChoice (fun i => h n (x i))
  exact ⟨U.pack y,pack_eq.mpr (U.all e)⟩

theorem packed (U : Ultra T) (p : Row) (xs : List (T → G)) :
    dot p (xs.map U.pack) = U.pack fun i => dot p (xs.map (· i)) := by
  induction p generalizing xs with
  | nil => rfl
  | cons n p ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons,dot,ih]
      rfl

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]


scoped instance : IsLinearOrder (U.Power G) where
  le_refl a := by
    obtain ⟨x,rfl⟩ := rep a
    exact U.all (fun i => show x i ≤ x i by grind)
  le_trans a b c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    intro s t
    exact U.mono (U.both s t) (fun i h => show x i ≤ z i by grind)
  le_antisymm a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    intro s t
    exact pack_eq.mpr (U.mono (U.both s t) fun i h => by grind)
  le_total a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    by_cases h : U.large (fun i => x i ≤ y i)
    · exact .inl h
    exact .inr (U.mono ((U.neg _).mpr h) fun i t => show y i ≤ x i by grind)

scoped instance : LawfulOrderLT (U.Power G) where
  lt_iff a b := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b
    change U.large (fun i => x i < y i) ↔ U.large (fun i => x i ≤ y i) ∧
      ¬ U.large (fun i => y i ≤ x i)
    rw [← U.neg,← U.and_iff]
    exact U.congr (U.all fun _ => LawfulOrderLT.lt_iff _ _)

scoped instance : OrderedAdd (U.Power G) where
  add_le_left_iff {a b} c := by
    obtain ⟨x,rfl⟩ := rep a; obtain ⟨y,rfl⟩ := rep b; obtain ⟨z,rfl⟩ := rep c
    exact U.congr (U.all fun _ => OrderedAdd.add_le_left_iff _)

end Power

variable {C G : Type} {c : Index → C}

theorem assign (xs : List Index) (inc : Increasing xs) (ys : List (Block C))
    (len : ys.length = xs.length) : ∃ f : Index → Block C, xs.map f = ys := by
  induction xs generalizing ys with
  | nil =>
    simp at len
    exact ⟨fun _ _ => ⟨[]⟩,by simp [len]⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp inc
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨f,h⟩ := ih b ys (by simpa using len)
      refine ⟨fun i => if i = x then y else f i,?_⟩
      rw [List.map_cons,if_pos rfl,← h]
      congr 1
      exact List.map_congr_left fun i hi => if_neg (fun (e : i = x) => Preorder.lt_irrefl x (e ▸ a i hi))

structure Demand where
  left : List Index
  right : List Index
  p : Row

abbrev Trials := List Demand

def Fits (c : Index → C) (f : Index → Block C) (xs : List Index) :=
  (xs.map f).Pairwise Separated ∧ ∀ i ∈ xs, ∀ a, c (f i a) = a

theorem finite (paint : Index.painted c) (test : List (Block C) → Row → Prop)
    (ts : Trials) :
    ∃ f : Index → Block C, ∀ d ∈ ts,
      (Increasing d.left → Fits c f d.left) ∧
      (Increasing d.left → Increasing d.right → d.left.length = d.right.length →
        (test (d.left.map f) d.p ↔ test (d.right.map f) d.p)) := by
  obtain ⟨zs,hz,m⟩ := sorted (ts.flatMap fun d => d.left ++ d.right)
  let ar : Demand → Nat := fun d => d.left.length
  obtain ⟨l,r,_,lr,_⟩ := paint.2 ⟨[]⟩ (c ⟨[]⟩)
  obtain ⟨bs,n,sep,col⟩ := blocks paint ⟨⟨[]⟩,r,lr⟩ (multiNeed 2 ar zs.length ts)
  obtain ⟨us,su,len,mono⟩ := all_arities [true,false] (by intro b; cases b <;> simp)
    ar zs.length ts (fun d us => decide (test us d.p)) bs (by rw [n]; exact Nat.le_refl _)
  obtain ⟨f,e⟩ := assign zs hz (us.take zs.length) (List.length_take_of_le len)
  have sub : (zs.map f).Sublist us := e.symm ▸ List.take_sublist _ _
  refine ⟨f,fun d hd => ?_⟩
  have left (h : Increasing d.left) : (d.left.map f).Sublist us :=
    ((embed h hz (fun i hi => m (List.mem_flatMap.mpr
      ⟨_,hd,List.mem_append_left _ hi⟩))).map f).trans sub
  constructor
  · intro h
    have t := (left h).trans su
    exact ⟨List.Pairwise.sublist t sep,fun i hi a =>
      (col _ (t.subset (List.mem_map.mpr ⟨_,hi,rfl⟩)) a).2⟩
  intro h k eq
  have right := ((embed k hz (fun i hi => m (List.mem_flatMap.mpr
      ⟨_,hd,List.mem_append_right _ hi⟩))).map f).trans sub
  obtain ⟨_,hom⟩ := mono d hd
  have t := (hom _ (left h) (List.length_map f)).trans
    (hom _ right ((List.length_map f).trans eq.symm)).symm
  simpa using t

/-- The finite color list fixes the order of slots in every block. -/
def block (cs : List C) (w : Index → C → List G) (i : Index) := cs.flatMap (w i)

def select (c : Index → C) (w : Index → C → List G) (i : Index) := w i (c i)

theorem width {A : Type} (xs : List A) (w : A → List G) (n : Nat)
    (h : ∀ i, (w i).length = n) : (xs.flatMap w).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.add_mul,Nat.add_comm]

section Projection
variable [IntModule G]

theorem slot (xs : List C) (u v : C → List G)
    (len : ∀ a, (u a).length = (v a).length) (a : C) (ha : a ∈ xs) :
    Project (xs.flatMap u) (xs.flatMap v) (u a) (v a) := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Project.head (len _)
    have e : (xs.flatMap u).length = (xs.flatMap v).length := by
      simp only [List.length_flatMap,len]
    exact (Project.tail (len x) e).trans (ih h)

theorem projection (cs : List C) (full : ∀ a, a ∈ cs) (w : Index → C → List G)
    (n : Nat) (size : ∀ i a, (w i a).length = n) (xs ys : List Index)
    (eq : xs.map c = ys.map c) :
    Project (xs.flatMap (block cs w)) (ys.flatMap (block cs w))
      (xs.flatMap (select c w)) (ys.flatMap (select c w)) := by
  have len : ∀ i, (block cs w i).length = cs.length * n :=
    fun i => width cs _ _ (size i)
  induction xs generalizing ys with
  | nil =>
    simp at eq
    subst ys
    exact ⟨rfl,fun p => ⟨p,rfl,rfl⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      simp only [List.flatMap_cons]
      have e := (len x).trans (len y).symm
      have k : (xs.flatMap (block cs w)).length = (ys.flatMap (block cs w)).length := by
        have t := congrArg List.length eq.2
        simp only [List.length_map] at t
        rw [width xs _ _ len,width ys _ _ len,t]
      refine ((Project.head e).trans ?_).append ((Project.tail e k).trans (ih ys eq.2))
      unfold select
      rw [eq.1]
      exact slot cs _ _ (fun a => (size x a).trans (size y a).symm) _ (full _)

end Projection

variable [IntModule G] [LT G]

/-- All arities, including much longer tuples than the four used by
the anchored order theorem. -/
def Uniform (K : List G) (w : Index → List G) :=
  ∀ xs ys : List Index, Increasing xs → Increasing ys → xs.length = ys.length →
    cone (K ++ xs.flatMap w) = cone (K ++ ys.flatMap w)

theorem by_color (K : List G) (cs : List C) (full : ∀ a, a ∈ cs)
    (w : Index → C → List G) (n : Nat) (size : ∀ i a, (w i a).length = n)
    (h : Uniform K (block cs w))
    (xs ys : List Index) (hx : Increasing xs) (hy : Increasing ys)
    (eq : xs.map c = ys.map c) :
    cone (K ++ xs.flatMap (select c w)) = cone (K ++ ys.flatMap (select c w)) := by
  have t := congrArg List.length eq
  simp only [List.length_map] at t
  have b : ∀ i, (block cs w i).length = cs.length * n :=
    fun i => width cs _ _ (size i)
  have k : (xs.flatMap (block cs w)).length = (ys.flatMap (block cs w)).length := by
    rw [width xs _ _ b,width ys _ _ b,t]
  exact ((Project.head rfl).append ((Project.tail rfl k).trans
    (projection cs full w n size xs ys eq))).same (h xs ys hx hy t)

variable {T : Type}

def diag (U : Ultra T) (K : List G) := K.map fun x => U.pack fun _ => x

theorem transfer (U : Ultra T) (K : List G) (vs : List (T → G)) (p : Row) :
    cone (diag U K ++ vs.map U.pack) p ↔
      U.large (fun t => cone (K ++ vs.map (· t)) p) := by
  let ks := K.map fun x (_ : T) => x
  have e : diag U K ++ vs.map U.pack = (ks ++ vs).map U.pack := by
    simp [diag,ks,Function.comp_def]
  rw [e,cone,packed]
  change U.large (fun t => dot p ((ks ++ vs).map (· t)) < 0) ↔ _
  simp [ks,Function.comp_def,cone]

abbrev Copies (C : Type) := Trials → Index → Block C

def localRow (n : Nat) (v : Index → Nat → G) (i : Index) := (List.range n).map (v i)

def lifted (U : Ultra Trials) (n : Nat) (v : Index → Nat → G) (f : Copies C)
    (i : Index) (a : C) :=
  (List.range n).map fun j => U.pack fun t => v (f t i a) j

def table (cs : List C) (n : Nat) (v : Index → Nat → G) (b : Block C) :=
  cs.flatMap fun a => localRow n v (b a)

theorem full_transfer (U : Ultra Trials) (f : Copies C) (cs : List C) (K : List G)
    (n : Nat) (v : Index → Nat → G) (xs : List Index) (p : Row) :
    cone (diag U K ++ xs.flatMap (block cs (lifted U n v f))) p ↔
      U.large (fun t => cone (K ++ (xs.map (f t)).flatMap (table cs n v)) p) := by
  let vs := xs.flatMap fun i => cs.flatMap fun a =>
    (List.range n).map fun j t => v (f t i a) j
  simpa only [vs,List.map_flatMap,List.map_map,Function.comp_def,block,lifted,
    List.flatMap_map,table,localRow] using! transfer U K vs p

def image (c : Index → C) (f : Index → Block C) (i : Index) := f i (c i)

theorem selected_transfer (U : Ultra Trials) (f : Copies C) (c : Index → C)
    (K : List G) (n : Nat) (v : Index → Nat → G) (xs : List Index) (p : Row) :
    cone (diag U K ++ xs.flatMap (select c (lifted U n v f))) p ↔
      U.large (fun t => cone (K ++ (xs.map (image c (f t))).flatMap (localRow n v)) p) := by
  let vs := xs.flatMap fun i => (List.range n).map fun j t => v (f t i (c i)) j
  simpa only [vs,List.map_flatMap,List.map_map,Function.comp_def,select,lifted,
    List.flatMap_map,image,localRow] using! transfer U K vs p

theorem finite_agreement (U : Ultra T) {A : Type} (xs : List A) (P : A → T → Prop) :
    U.large (fun t => ∀ x ∈ xs, U.large (P x) ↔ P x t) := by
  induction xs with
  | nil => exact U.all fun _ => by simp
  | cons a xs ih =>
    have h : U.large (fun t => U.large (P a) ↔ P a t) := by
      by_cases e : U.large (P a)
      · exact U.mono e fun _ ha => iff_of_true e ha
      exact U.mono ((U.neg _).mpr e) fun _ ha => iff_of_false e ha
    exact U.mono (U.both h ih) fun _ t => List.forall_mem_cons.mpr t

/-- A finite batch of signs on arbitrary lists from a common finite
support has one actual witness. A repeated position has the same image
throughout, even across comparisons or differently ordered lists. -/
def Reflected {H : Type} [IntModule H] [LT H] (c : Index → C)
    (K : List G) (v : Index → List G) (D : List H) (w : Index → List H) :=
  ∀ zs : List Index, Increasing zs → ∀ tests : List (List Index × Row),
    ∃ g : Index → Index, Increasing (zs.map g) ∧ (zs.map g).map c = zs.map c ∧
      ∀ a ∈ tests, cone (D ++ a.1.flatMap w) a.2 ↔ cone (K ++ (a.1.map g).flatMap v) a.2

theorem reflect (U : Ultra Trials) (f : Copies C)
    (fit : ∀ zs, Increasing zs → U.large fun t => Fits c (f t) zs)
    (K : List G) (n : Nat) (v : Index → Nat → G) :
    Reflected c K (localRow n v) (diag U K) (select c (lifted U n v f)) := by
  intro zs hz tests
  let P := fun (a : List Index × Row) (t : Trials) =>
    cone (K ++ (a.1.map (image c (f t))).flatMap (localRow n v)) a.2
  obtain ⟨t,⟨sep,col⟩,ok⟩ := U.hits (U.both (fit zs hz) (finite_agreement U tests P))
  refine ⟨image c (f t),List.pairwise_map.mpr ?_,?_,fun a ha =>
    (selected_transfer U f c K n v _ _).trans (ok _ ha)⟩
  · exact (List.pairwise_map.mp sep).imp fun {i j} h => h (c i) (c j)
  · rw [List.map_map]
    exact List.map_congr_left fun i hi => col i hi (c i)

/-- Simultaneously homogenize the group array. The old common
column is carried diagonally. The local columns are reselected together.
The chosen dense coloring is retained, and the complete block statement
supports the later choice of anchors. -/
theorem homogenize (paint : Index.painted c) (cs : List C) (full : ∀ a, a ∈ cs)
    (K : List G) (n : Nat) (v : Index → Nat → G) :
    ∃ (U : Ultra Trials) (w : Index → C → List (U.Power G)),
      (∀ i a, (w i a).length = n) ∧
      Uniform (diag U K) (block cs w) ∧
      Group54.Homogeneous (diag U K) (block cs w) ∧
      (∀ xs ys : List Index, Increasing xs → Increasing ys → xs.map c = ys.map c →
        cone (diag U K ++ xs.flatMap (select c w)) =
          cone (diag U K ++ ys.flatMap (select c w))) ∧
      Reflected c K (localRow n v) (diag U K) (select c w) := by
  let test := fun bs : List (Block C) => cone (K ++ bs.flatMap (table cs n v))
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice (finite paint test)
  obtain ⟨U,fine⟩ := Ultra.fine Demand
  let w := lifted U n v f
  have size : ∀ i a, (w i a).length = n := by simp [w,lifted]
  have h : Uniform (diag U K) (block cs w) := by
    intro xs ys hx hy e
    funext p
    apply propext
    unfold w
    rw [full_transfer,full_transfer]
    exact U.congr (U.mono (fine ⟨xs,ys,p⟩) fun t m => (ok t _ m).2 hx hy e)
  refine ⟨U,w,size,h,⟨?_,fun xs ys hx hy eq _ => h xs ys hx hy eq⟩,
    by_color _ cs full _ n size h,reflect U f ?_ K n v⟩
  · exact fun i j => (width cs _ _ (size i)).trans (width cs _ _ (size j)).symm
  · exact fun zs hz => U.mono (fine ⟨zs,zs,[]⟩) fun t m => (ok t _ m).1 hz

variable {H : Type} [IntModule H] [LT H] {K : List G} {v : Index → List G}
    {D : List H} {w : Index → List H}

/-- A word test can use an arbitrary Boolean combination of the
specified signs, with the test chosen separately for each color word. -/
theorem Reflected.word (h : Reflected c K v D w)
    (rows : List C → List Row) (accept : List C → List Prop → Prop)
    (old : ∀ xs : List Index, Increasing xs →
      accept (xs.map c) ((rows (xs.map c)).map (cone (K ++ xs.flatMap v))))
    (xs : List Index) (hx : Increasing xs) :
    accept (xs.map c) ((rows (xs.map c)).map (cone (D ++ xs.flatMap w))) := by
  obtain ⟨g,ig,e,t⟩ := h xs hx ((rows (xs.map c)).map (xs,·))
  have r := old _ ig
  rw [e] at r
  have same : (rows (xs.map c)).map (cone (D ++ xs.flatMap w)) =
      (rows (xs.map c)).map (cone (K ++ (xs.map g).flatMap v)) :=
    List.map_congr_left fun p hp => propext (t (xs,p) (List.mem_map.mpr ⟨_,hp,rfl⟩))
  rwa [same]

/-- A row applied to a whole list of linear forms reduces to a single
row on the common and local coordinates. -/
def combine : Row → List Row → Row
  | m::ms, p::ps => sum (times m p) (combine ms ps)
  | _, _ => []

omit [LT G] in
theorem combination (q : Row) (ps : List Row) (X : List G) :
    dot q (ps.map fun p => dot p X) = dot (combine q ps) X := by
  induction q generalizing ps with
  | nil => rfl
  | cons m ms ih =>
    cases ps with
    | nil => rfl
    | cons p ps => rw [List.map_cons,dot,combine,dot_sum,dot_times,ih]

/-- After substitution, the finite sign vector determines the discrete
output and the list of available linear forms. Test both a row and its
negative to distinguish a zero. -/
structure Report (A : Type) where
  rows : List Row
  output : List Prop → A
  forms : List Prop → List Row

variable {A : Type}

def Report.read (r : Report A) (X : List G) :=
  let signs := r.rows.map (cone X)
  (r.output signs, cone ((r.forms signs).map fun p => dot p X))

def Report.tests (r : Report A) (X : List G) (q : Row) :=
  combine q (r.forms (r.rows.map (cone X))) :: r.rows

theorem Report.agree (r : Report A) (X : List G) (Y : List H) (q : Row)
    (h : ∀ p ∈ r.tests X q, cone X p ↔ cone Y p) :
    (r.read X).1 = (r.read Y).1 ∧ ((r.read X).2 q ↔ (r.read Y).2 q) := by
  obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
  have e : r.rows.map (cone X) = r.rows.map (cone Y) :=
    List.map_congr_left fun p hp => propext (b p hp)
  unfold Report.read
  simp only [← e]
  refine ⟨True.intro,?_⟩
  unfold cone
  rw [combination,combination]
  exact a

/-- Both reports can include arbitrarily many forms. One row of the
comparison is tested at a time together with both entire sign lists.
The premise need only hold on common copies of the ordered union. -/
theorem Reflected.compare (h : Reflected c K v D w)
    (xs ys zs : List Index) (hz : Increasing zs) (a b : Report A)
    (old : ∀ g : Index → Index, Increasing (zs.map g) → (zs.map g).map c = zs.map c →
      a.read (K ++ (xs.map g).flatMap v) = b.read (K ++ (ys.map g).flatMap v)) :
    a.read (D ++ xs.flatMap w) = b.read (D ++ ys.flatMap w) := by
  let X := D ++ xs.flatMap w
  let Y := D ++ ys.flatMap w
  have each (q : Row) : (a.read X).1 = (b.read Y).1 ∧
      ((a.read X).2 q ↔ (b.read Y).2 q) := by
    obtain ⟨g,ig,e,t⟩ := h zs hz (((a.tests X q).map (xs,·)) ++ ((b.tests Y q).map (ys,·)))
    have u := a.agree X (K ++ (xs.map g).flatMap v) q
      (fun p hp => t (xs,p) (List.mem_append_left _ (List.mem_map.mpr ⟨_,hp,rfl⟩)))
    have z := b.agree Y (K ++ (ys.map g).flatMap v) q
      (fun p hp => t (ys,p) (List.mem_append_right _ (List.mem_map.mpr ⟨_,hp,rfl⟩)))
    rw [old g ig e] at u
    exact ⟨u.1.trans z.1.symm,u.2.trans z.2.symm⟩
  exact Prod.ext (each []).1 (funext fun q => propext (each q).2)

theorem Reflected.pair (h : Reflected c K v D w)
    (xs ys : List Index) (hx : Increasing xs) (hy : Increasing ys) (a b : Report A)
    (old : ∀ us vs : List Index, Increasing us → Increasing vs →
      us.map c = xs.map c → vs.map c = ys.map c →
      a.read (K ++ us.flatMap v) = b.read (K ++ vs.flatMap v)) :
    a.read (D ++ xs.flatMap w) = b.read (D ++ ys.flatMap w) := by
  obtain ⟨zs,hz,m⟩ := sorted (xs ++ ys)
  apply h.compare xs ys zs hz a b
  intro g inc eq
  have part (us : List Index) (hu : Increasing us) (sub : us ⊆ xs ++ ys) :
      Increasing (us.map g) ∧ (us.map g).map c = us.map c := by
    have s := embed hu hz (fun i hi => m (sub hi))
    rw [List.map_map] at eq ⊢
    exact ⟨List.Pairwise.sublist (s.map g) inc,
      List.map_congr_left fun i hi => List.map_inj_left.mp eq i (s.subset hi)⟩
  obtain ⟨ix,ex⟩ := part xs hx (fun _ hi => List.mem_append_left _ hi)
  obtain ⟨iy,ey⟩ := part ys hy (fun _ hi => List.mem_append_right _ hi)
  exact old _ _ ix iy ex ey

open Group54
variable [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

/-- No uniform bound on word length, row counts or comparison length
is required. The two reports may depend jointly on the two words. -/
structure Requirements (C A : Type) where
  words : List C → List Row → (List Prop → Prop) → Prop
  pairs : List C → List C → Report A → Report A → Prop

section
omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

def Requirements.Holds (R : Requirements C A) (c : Index → C)
    (K : List G) (v : Index → List G) :=
  (∀ xs : List Index, Increasing xs → ∀ rows accept, R.words (xs.map c) rows accept →
    accept (rows.map (cone (K ++ xs.flatMap v)))) ∧
  (∀ xs ys : List Index, Increasing xs → Increasing ys →
    ∀ a b, R.pairs (xs.map c) (ys.map c) a b →
      a.read (K ++ xs.flatMap v) = b.read (K ++ ys.flatMap v))

theorem Reflected.preserves (h : Reflected c K v D w)
    {R : Requirements C A} (old : R.Holds c K v) : R.Holds c D w := by
  constructor
  · intro xs hx rows accept req
    obtain ⟨g,ig,e,t⟩ := h xs hx (rows.map (xs,·))
    have same : rows.map (cone (D ++ xs.flatMap w)) =
        rows.map (cone (K ++ (xs.map g).flatMap v)) :=
      List.map_congr_left fun p hp => propext (t (xs,p) (List.mem_map.mpr ⟨_,hp,rfl⟩))
    rw [same]
    exact old.1 _ ig rows accept (by rwa [e])
  · intro xs ys hx hy a b req
    exact h.pair xs ys hx hy a b fun us vs hu hv e f =>
      old.2 us vs hu hv a b (by rwa [e,f])

end
end EH26.Frame.Joint55
