module

public import EH26.Source50

/-! Pre-answer projection survives minimization. At each formula we adjoin
the finitely many exterior positions used by fixed coordinates. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 EH25.SweepOnline
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

inductive Visible {B K : Type} [Zero K] (r : World B K) (zs xs : List (Index × Index)) :
    K → K → Prop
  | zero : Visible r zs xs 0 0
  | base (i k : Nat) : Visible r zs xs (r.base i k) (r.base i k)
  | X {i j : Index} (m : (i,j) ∈ zs ++ xs) (k : Nat) : Visible r zs xs (r.X i k) (r.X j k)
  | Z {i j : Index} (m : (i,j) ∈ zs) (k : Nat) : Visible r zs xs (r.Z i k) (r.Z j k)

theorem diag {α : Type} {i : α} {xs : List α} (h : i ∈ xs) : (i,i) ∈ xs.zip xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact .head _
    exact .tail _ (ih m)

theorem lookup {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β}
    (h : (a,b) ∈ xs.zip ys) : ∃ k : Nat, xs[k]? = some a ∧ ys[k]? = some b := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with e|m
      · exact ⟨0,congrArg (fun p => some (Prod.fst p)) e.symm,
          congrArg (fun p => some (Prod.snd p)) e.symm⟩
      obtain ⟨k,u,v⟩ := ih m
      exact ⟨k+1,u,v⟩

theorem zipped {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β} {k : Nat}
    (h : xs[k]? = some a) (g : ys[k]? = some b) : (a,b) ∈ xs.zip ys := by
  induction k generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases ys with
      | nil => simp at g
      | cons y ys => exact .tail _ (ih h g)

theorem zipMap {α β γ δ : Type} {a : α} {b : β} {xs : List α} {ys : List β}
    (f : α → γ) (g : β → δ) (h : (a,b) ∈ xs.zip ys) :
    (f a,g b) ∈ (xs.map f).zip (ys.map g) := by
  rw [List.zip_map]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

def view (w : Index → Tape F) (rs ts : List Index) :=
  read (rs.map w ++ ts.map (hide ∘ w))

theorem original (h : Profile (.play s l) T c v)
    (ps : List Index) (a : Index) (fs qs : List Index) (b : Index) (gs : List Index)
    (x : Increasing (ps ++ a::fs)) (y : Increasing (qs ++ b::gs))
    (past : ps.map (c ∘ direction l.back) = qs.map (c ∘ direction l.back))
    (now : l.prior (c (direction l.back a)) = l.prior (c (direction l.back b)))
    (later : fs.map (l.prior ∘ c ∘ direction l.back) = gs.map (l.prior ∘ c ∘ direction l.back)) :
    Same (view (v ∘ direction l.back) (ps ++ [a]) fs)
      (view (v ∘ direction l.back) (qs ++ [b]) gs) := by
  let d := direction l.back
  intro p
  have u := projection h.coherent (ps.map d) (d a) (fs.map d) (qs.map d) (d b) (gs.map d)
    (by simpa only [List.map_append,List.map_cons] using ordered x l.back)
    (by simpa only [List.map_append,List.map_cons] using ordered y l.back)
    (by rw [List.map_map,List.map_map]; exact past) now
    (by rw [List.map_map,List.map_map]; exact later) p
  simpa [view,snapshot,logged,Function.comp_def,d] using u

omit [LT F] in
theorem view_read {w : Index → Tape F} {rs ts us vs : List Index} (len : rs.length = us.length)
    {i j : Index} (d k : Nat)
    (h : (i,j) ∈ rs.zip us ∨ ((i,j) ∈ ts.zip vs ∧ d ≠ 0)) :
    ∃ n, view w rs ts d n k = w i d k ∧ view w us vs d n k = w j d k := by
  rcases h with h|⟨h,hd⟩
  · obtain ⟨m,t,r⟩ := lookup h
    have a := (List.getElem?_eq_some_iff.mp t).choose
    have b := (List.getElem?_eq_some_iff.mp r).choose
    exact ⟨m,by simp [view,Trajectory.read,List.getElem?_append,a,(List.getElem?_eq_some_iff.mp t).choose_spec],by simp [view,Trajectory.read,List.getElem?_append,b,(List.getElem?_eq_some_iff.mp r).choose_spec]⟩
  obtain ⟨m,t,r⟩ := lookup h
  cases d with
  | zero => contradiction
  | succ d =>
    exact ⟨rs.length+m,by simp [view,Trajectory.read,List.getElem?_append,Nat.not_lt.mpr (Nat.le_add_right rs.length m),t,hide,push,tail],
      by simp [view,Trajectory.read,List.getElem?_append,len,Nat.not_lt.mpr (Nat.le_add_right us.length m),r,hide,push,tail]⟩

variable {K : Type} [Lean.Grind.Field K] [LT K]

def Raw (j : Map F K) (w : Index → Tape F) (zs xs : List (Index × Index)) (x y : K) :=
  (x = 0 ∧ y = 0) ∨ ∃ i i' d k, ((i,i') ∈ zs ∨ ((i,i') ∈ xs ∧ d ≠ 0)) ∧
    x = j.map (w i d k) ∧ y = j.map (w i' d k)

theorem flatRaw (j : Map F K) (w : Index → Tape F) (s : Schedule A)
    {zs xs : List (Index × Index)} {i i' : Index} (h : (i,i') ∈ zs ++ xs) (n : Nat) :
    Raw j w zs xs (j.map (flat s (w i) n)) (j.map (flat s (w i') n)) := by
  cases e : (cells s)[n]? with
  | none => exact .inl (by simp [flat,e,Review49.map_zero])
  | some p =>
    obtain ⟨d,k⟩ := p
    exact .inr ⟨i,i',d+1,k,(List.mem_append.mp h).imp_right fun m => ⟨m,by omega⟩,
      by simp [flat,e],by simp [flat,e]⟩

theorem rawTerm {j : Map F K} {w : Index → Tape F} {rs ts us vs : List Index}
    (len : rs.length = us.length) {x y : K} (h : Raw j w (rs.zip us) (ts.zip vs) x y) :
    ∃ t : Term, t.eval (ops K) (j.env (view w rs ts)) = x ∧
      t.eval (ops K) (j.env (view w us vs)) = y := by
  rcases h with ⟨rfl,rfl⟩|⟨i,i',d,k,m,rfl,rfl⟩
  · exact ⟨.int 0,Subst.zero,Subst.zero⟩
  obtain ⟨n,u,v⟩ := view_read (w:=w) len d k m
  exact ⟨.var d n k,congrArg j.map u,congrArg j.map v⟩

theorem finite_subst {e f g u : Env K} (h : Same e f) (p : Sentence)
    (avail : ∀ d i k, (d,i,k) ∈ Fiber.used p →
      ∃ t : Term, t.eval (ops K) e = g d i k ∧ t.eval (ops K) f = u d i k) :
    p.holds (ops K) g ↔ p.holds (ops K) u := by
  let a : Env Term := fun d i k =>
    if m : (d,i,k) ∈ Fiber.used p then (avail d i k m).choose else .int 0
  let e' (b : Env K) : Env K := fun d i k => (a d i k).eval (ops K) b
  have sub (b : Env K) : Subst.Realizes a b (e' b) := fun _ _ _ => rfl
  refine (Fiber.formulas p (e:=e' e) (f:=g) ?_).symm.trans
    ((h.substitute a (sub e) (sub f) p).trans (Fiber.formulas p ?_))
  · intro d i k m
    simp only [e',a,dif_pos m]
    exact (avail d i k m).choose_spec.1
  intro d i k m
  simp only [e',a,dif_pos m]
  exact (avail d i k m).choose_spec.2

theorem pool {α : Type} (l : List α) (p : Index → Prop) (R : α → List Index → Prop)
    (h : ∀ a, ∃ xs, (∀ i ∈ xs, p i) ∧ ∀ ys, xs ⊆ ys → R a ys) :
    ∃ ys : List Index, Increasing ys ∧ (∀ i ∈ ys, p i) ∧ ∀ a ∈ l, R a ys := by
  let x (a : α) := (h a).choose
  obtain ⟨us,inc,sub⟩ := sorted (l.flatMap x)
  refine ⟨us.filter (fun i => decide (p i)),inc.sublist List.filter_sublist,
    fun i m => of_decide_eq_true (List.mem_filter.mp m).2,fun a m => ?_⟩
  exact (h a).choose_spec.2 _ fun i n => List.mem_filter.mpr
    ⟨sub (List.mem_flatMap.mpr ⟨a,m,n⟩),decide_eq_true ((h a).choose_spec.1 i n)⟩

def LeftOf (t : List Bool) (i : Index) := ∀ x, i < copy t x
def RightOf (t : List Bool) (i : Index) := ∀ x, copy t x < i

theorem surround (t : List Bool) (ls rs : List Index)
    (hl : Increasing ls) (hr : Increasing rs) (u : ∀ i ∈ ls, LeftOf t i)
    (v : ∀ i ∈ rs, RightOf t i) {ps : List Index} {a : Index} {fs : List Index}
    (h : Increasing (ps ++ a::fs)) :
    Increasing (ls ++ ps.map (copy t) ++ copy t a :: (fs.map (copy t) ++ rs)) := by
  have w : Increasing ((ps ++ a::fs).map (copy t)) :=
    List.pairwise_map.mpr (h.imp (fun e => (reflects t _ _).mpr e))
  suffices Increasing (ls ++ ((ps ++ a::fs).map (copy t) ++ rs)) by simpa using this
  refine List.pairwise_append.mpr ⟨hl,List.pairwise_append.mpr ⟨w,hr,?_⟩,?_⟩
  · intro i m j n
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact v j n x
  intro i m j n
  rcases List.mem_append.mp n with n|n
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp n
    exact u i m x
  exact Lean.Grind.Preorder.lt_trans (u i m a) (v j n a)

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat}

theorem project (h : Profile (.play s l) T c v) (P : Placed s l c v iv J deg)
    (ps : List Index) (a : Index) (fs qs : List Index) (b : Index) (gs : List Index)
    (x : Increasing (ps ++ a::fs)) (y : Increasing (qs ++ b::gs))
    (past : ps.map P.N.r.color = qs.map P.N.r.color)
    (now : l.prior (P.N.r.color a) = l.prior (P.N.r.color b))
    (later : fs.map (l.prior ∘ P.N.r.color) = gs.map (l.prior ∘ P.N.r.color))
    (e f : Env P.N.F)
    (ok : ∀ d i k, Visible P.N.r ((ps ++ [a]).zip (qs ++ [b])) (fs.zip gs) (e d i k) (f d i k)) :
    Same e f := by
  obtain ⟨j,t,co,hx,hz,base⟩ := Review49.Placed.source P
  let w := v ∘ direction l.back
  let R (a' : Fiber.Slot) (us : List Index) :=
    ∀ ls rs : List Index, (∀ i ∈ us, LeftOf t i → i ∈ ls) →
      (∀ i ∈ us, RightOf t i → i ∈ rs) →
      Raw j w (ls.zip ls ++ ((ps ++ [a]).map (copy t)).zip ((qs ++ [b]).map (copy t)))
        ((fs.map (copy t)).zip (gs.map (copy t)) ++ rs.zip rs)
        (e a'.1 a'.2.1 a'.2.2) (f a'.1 a'.2.1 a'.2.2)
  intro p
  have aux (slot : Fiber.Slot) :
      ∃ xs, (∀ i ∈ xs, LeftOf t i ∨ RightOf t i) ∧ ∀ ys, xs ⊆ ys → R slot ys := by
    obtain ⟨d,i,k⟩ := slot
    have vis := ok d i k
    unfold R
    simp only
    generalize e d i k = m, f d i k = n at vis ⊢
    cases vis with
    | zero => exact ⟨[],by simp,fun _ _ _ _ _ _ => .inl ⟨rfl,rfl⟩⟩
    | base i k =>
      rcases base i k with z|⟨u,n,h,e'⟩|⟨u,n,h,e'⟩
      · exact ⟨[],by simp,fun _ _ _ _ _ _ => .inl ⟨z,z⟩⟩
      · refine ⟨[u],by simpa using! h,fun ys m ls rs l' r' => ?_⟩
        rw [e']
        apply flatRaw j w s
        rcases h with h|h
        · exact List.mem_append_left _ (List.mem_append_left _ (diag (l' u (m (.head _)) h)))
        exact List.mem_append_right _ (List.mem_append_right _ (diag (r' u (m (.head _)) h)))
      · refine ⟨[u],by simp; exact .inl h,fun ys m ls rs l' _ =>
          .inr ⟨u,u,0,n,.inl (List.mem_append_left _ (diag (l' u (m (.head _)) h))),e',e'⟩⟩
    | @X i i' m n =>
      refine ⟨[],by simp,fun ys _ ls rs _ _ => ?_⟩
      rw [hx,hx]
      apply flatRaw j w s
      rcases List.mem_append.mp m with m|m
      · exact List.mem_append_left _ (List.mem_append_right _ (zipMap _ _ m))
      exact List.mem_append_right _ (List.mem_append_left _ (zipMap _ _ m))
    | @Z i i' m n =>
      exact ⟨[],by simp,fun ys _ ls rs _ _ =>
        .inr ⟨copy t i,copy t i',0,n,.inl (List.mem_append_right _ (zipMap _ _ m)),hz i n,hz i' n⟩⟩
  obtain ⟨us,inc,_,eq⟩ := pool (Fiber.used p) _ R aux
  let ls := us.filter (fun i => decide (LeftOf t i))
  let rs := us.filter (fun i => decide (RightOf t i))
  have order := @surround t ls rs (inc.sublist List.filter_sublist) (inc.sublist List.filter_sublist)
    (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)
    (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)
  have col : (c ∘ direction l.back) ∘ copy t = P.N.r.color := funext fun i => (co i).symm
  have same := original h _ _ _ _ _ _ (order x) (order y)
    (by simp only [List.map_append,List.map_map,col,past]) (by rw [co,co] at now; exact now)
    (by
      rw [List.map_append,List.map_append,List.map_map,List.map_map]
      rw [← col] at later
      exact congrArg (· ++ rs.map (l.prior ∘ c ∘ direction l.back)) later)
  have mapped : Same (j.env _) (j.env _) := fun q =>
    (j.holds_iff _ (Field.Uni.P.library iv).laws (Field.Uni.P.library P.N.iv).laws q).trans
      ((same q).trans (j.holds_iff _ (Field.Uni.P.library iv).laws (Field.Uni.P.library P.N.iv).laws q).symm)
  apply finite_subst mapped
  intro d i k m
  have len : ps.length = qs.length := by simpa using congrArg List.length past
  have len' : fs.length = gs.length := by simpa using congrArg List.length later
  apply rawTerm (by simp [len])
  rw [List.append_assoc,List.append_assoc,List.zip_append rfl,List.zip_append (l₁:=fs.map (copy t)) (by simpa using len')]
  simpa only [List.map_append,List.map_singleton] using eq _ m ls rs
    (fun _ m h => List.mem_filter.mpr ⟨m,decide_eq_true h⟩)
    (fun _ m h => List.mem_filter.mpr ⟨m,decide_eq_true h⟩)

end EH26.Frame.Profile50
