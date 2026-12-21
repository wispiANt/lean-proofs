module

public import BM.ScaleLex
public import BM.CompileFlat

@[expose] public section

/-! Interpret a scale certificate in an ordered list of coordinates,
and transport the leading coefficient along every finite sublist. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame.Linear
open EH26.Valued (coordinate)
open BM.Compile
variable {G : Type} [IntModule G] {X : Type} {c r : Nat}

def columnsOf (n : Nat) (v : X → List G) : List (X → G) :=
  (List.range n).map (fun j i => coordinate (v i) j)

theorem read_columns (n : Nat) (v : X → List G) (x : X) (h : (v x).length = n) :
    (columnsOf n v).map (· x) = v x := by
  rw [columnsOf,List.map_map]
  exact read_range _ _ h

def ycol (D : Dir G c r) (d : Nat) : Name c r → List G
  | .inl i => D.y i
  | .inr _ => List.replicate d 0

def xcol (D : Dir G c r) (k i : Nat) : Name c r → List G
  | .inl j => D.b j
  | .inr (j,m) => if m = i then D.w j else List.replicate k 0

theorem val_apply (p : Test) (ys : List (X → G)) (xs : List (List (X → G))) (a : X) :
    p.val ys xs a = p.val (ys.map (· a)) (xs.map (List.map (· a))) := by
  have aux (rs : List Row) (as : List (List (X → G))) :
      (rs.zipWith dot as).sum a = (rs.zipWith dot (as.map (List.map (· a)))).sum := by
    induction rs generalizing as with
    | nil => rfl
    | cons r rs ih =>
      cases as with
      | nil => rfl
      | cons y as =>
        rw [List.map_cons,List.zipWith_cons_cons,List.zipWith_cons_cons,List.sum_cons,List.sum_cons]
        change dot r y a + (rs.zipWith dot as).sum a = _
        rw [dot_apply,ih]
  change dot p.common ys a + (p.each.zipWith dot xs).sum a = _
  rw [dot_apply,aux]; rfl

def liftName (is : List Nat) : Name c r → Name c r
  | .inl i => .inl i
  | .inr (j,m) => .inr (j,is[m]?.getD 0)

theorem liftAbove (t : Table c r) {is : List Nat} (inc : is.Pairwise (· < ·))
    {a b : Name c r} (ha : Inside is.length a) (hb : Inside is.length b) :
    above t (liftName is a) (liftName is b) = above t a b := by
  rcases a with i|⟨j,m⟩ <;> rcases b with k|⟨l,n⟩
  · rfl
  · rfl
  · rfl
  change m < is.length at ha
  change n < is.length at hb
  have e : compare is[m] is[n] = compare m n := by
    rcases Nat.lt_trichotomy m n with lt|eq|gt
    · rw [Nat.compare_eq_lt.mpr lt,Nat.compare_eq_lt.mpr
        (List.pairwise_iff_getElem.mp inc _ _ ha hb lt)]
    · subst n; simp
    rw [Nat.compare_eq_gt.mpr gt,Nat.compare_eq_gt.mpr
      (List.pairwise_iff_getElem.mp inc _ _ hb ha gt)]
  simp [above,liftName,label,ord,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,e]

theorem lifted {n : Nat} {is : List Nat} (s : is.Sublist (List.range n))
    {a : Name c r} (ha : Inside is.length a) : Inside n (liftName is a) := by
  rcases a with i|⟨j,m⟩
  · trivial
  change m < is.length at ha
  simp [liftName,Inside,List.getElem?_eq_getElem ha,List.mem_range.mp (s.subset (List.getElem_mem ha))]

theorem absent (D : Dir G c r) (k : Nat) (j : Fin r) (m : Nat)
    (rs : List Row) (is : List Nat) (h : m ∉ is) :
    (rs.zipWith dot (is.map (fun i => xcol D k i (.inr (j,m))))).sum = 0 := by
  induction rs generalizing is with
  | nil => rfl
  | cons b rs ih =>
    cases is with
    | nil => rfl
    | cons i is =>
      simp only [List.mem_cons,_root_.not_or] at h
      rw [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih _ h.2,xcol,ite_eq_right h.1,
        Directions.zeros,AddCommMonoid.zero_add]

theorem present (D : Dir G c r) (k : Nat) (j : Fin r)
    (rs : List Row) (is : List Nat) (nd : is.Nodup) (len : is.length = rs.length)
    (m : Nat) (hm : m < is.length) :
    (rs.zipWith dot (is.map (fun i => xcol D k i (.inr (j,is[m]))))).sum =
      dot (rs[m]?.getD []) (D.w j) := by
  induction is generalizing rs m with
  | nil => simp at hm
  | cons i is ih =>
    cases rs with
    | nil => simp at len
    | cons b rs =>
      obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.zipWith_cons_cons,List.sum_cons]
      cases m with
      | zero =>
        simp only [List.getElem_cons_zero,List.getElem?_cons_zero,Option.getD_some]
        rw [absent _ _ _ _ _ _ out,xcol,ite_eq_left rfl,AddCommMonoid.add_zero]
      | succ m =>
        have lt : m < is.length := by simp at hm; exact hm
        have ne : is[m] ≠ i := fun h => out (h ▸ List.getElem_mem lt)
        simp only [List.getElem_cons_succ,List.getElem?_cons_succ]
        rw [ih rs uniq (by simpa using len) m lt,xcol,ite_eq_right ne,Directions.zeros,AddCommMonoid.zero_add]

variable {d k : Nat} {D : Dir G c r} {is : List Nat}

def value (D : Dir G c r) (d k : Nat) (p : Test) (is : List Nat) :=
  p.val (columnsOf d (ycol D d)) (is.map (fun i => columnsOf k (xcol D k i)))

theorem value_eq (h : D.Sized d k) (p : Test) (a : Name c r) :
    value D d k p is a = p.val (ycol D d a) (is.map fun i => xcol D k i a) := by
  have y : (ycol D d a).length = d := by
    rcases a with i|⟨j,m⟩
    · exact h.1 i
    simp [ycol]
  have x (i : Nat) : (xcol D k i a).length = k := by
    rcases a with j|⟨j,m⟩
    · exact h.2.1 j
    rw [xcol]
    split
    · exact h.2.2 j
    simp
  rw [value,val_apply,read_columns _ _ _ y,List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => read_columns _ _ _ (x i))

theorem value_lift (h : D.Sized d k) (p : Test) (nd : is.Nodup)
    (len : is.length = p.each.length) (a : Name c r) (ha : Inside is.length a) :
    value D d k p is (liftName is a) = D.coeff p a := by
  rw [value_eq h]
  rcases a with i|⟨j,m⟩
  · simp [liftName,ycol,xcol,Dir.coeff,List.map_const',len]
  change m < is.length at ha
  simp only [liftName,List.getElem?_eq_getElem ha,Option.getD_some,Test.val,ycol,
    Directions.zeros,AddCommMonoid.zero_add,Dir.coeff]
  exact present D k j _ _ nd len m ha

theorem value_origin (h : D.Sized d k) (p : Test) (a : Name c r) :
    value D d k p is a = 0 ∨ ∃ b : Name c r, Inside is.length b ∧ a = liftName is b := by
  rcases a with i|⟨j,m⟩
  · exact .inr ⟨.inl i,trivial,rfl⟩
  by_cases mem : m ∈ is
  · obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp mem
    exact .inr ⟨.inr (j,u),hu,by simp [liftName,List.getElem?_eq_getElem hu]⟩
  left
  rw [value_eq h,Test.val,ycol,Directions.zeros,AddCommMonoid.zero_add,absent _ _ _ _ _ _ mem]

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {t : Table c r}

theorem pass_lex (ht : Valid t) (h : D.Sized d k) (p : Test) (hp : D.Passes t p)
    {n : Nat} (sub : is.Sublist (List.range n)) (len : is.length = p.each.length) :
    (lex (Compile.sorted t n)).sign (value D d k p is) = p.sign := by
  have inc := List.pairwise_lt_range.sublist sub
  have nd : is.Nodup := List.nodup_range.sublist sub
  have eq := value_lift h p nd len
  rcases hp with ⟨zero,all⟩|⟨a,ha,nz,sg,q⟩
  · rw [zero]
    apply lex_zero
    intro a _
    rcases value_origin (is:=is) h p a with z|⟨b,hb,rfl⟩
    · exact z
    rw [eq b hb,all b (len ▸ hb)]
  rw [← len] at ha
  rw [lex_lead (a:=liftName is a) (ordered ht n)
    ((mem_sorted _ _ _).mpr (lifted sub ha)) (by rw [eq a ha]; exact nz),eq a ha,sg]
  intro b _ gt
  rcases value_origin (is:=is) h p b with z|⟨b,hb,rfl⟩
  · exact z
  rw [liftAbove t inc hb ha] at gt
  exact (eq b hb).trans (q b (len ▸ hb) gt)

theorem sound (div : Divisible G) (nz : Nonzero G) {ts : List Test}
    (cert : Certificate G c r d k ts) (n : Nat) : Feasible G d k ts n := by
  obtain ⟨t,D,ht,h,pass⟩ := cert
  let y := columnsOf d (ycol D d)
  let xs := (List.range n).map (fun i => columnsOf k (xcol D k i))
  have l : y.length = d := by simp [y,columnsOf]
  have m : xs.length = n := by simp [xs]
  have sizes : ∀ x ∈ xs, x.length = k := by simp [xs,columnsOf]
  rw [← l,← m]
  apply Compile.transfer (lex (Compile.sorted t n)) div nz (piDiv div) y xs sizes
  intro p mem zs sub len
  obtain ⟨is,ss,rfl⟩ := List.sublist_map_iff.mp sub
  exact pass_lex ht h p (pass p mem) ss (by simpa using len)

end BM.Scale
