module

public import EH26.Pure46Components

/-! Compare the two named initial segments of every
component, including comparisons across distinct rows. Transfer one
scalar witness for the entire finite family by taking the difference
of adjacent segments. All output sentences use only two environments
and are independent of the number of rows. -/

@[expose] public section
namespace EH26.Frame.Pure46
open Std Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Gap45.Data

variable {F I : Type}

def pair (e f : Env F) : Env F :=
  fun l i j => if l % 2 = 0 then e (l/2) i j else f (l/2) i j

def side (b : Nat) : Env Term := fun l i j => .var (2*l + b) i j

/-- Does the first named segment have a point outside the second? -/
def diff (p q : Sentence) :=
  Sentence.ex 1 1 (.both (Subst.apply (Subst.lift (side 0)) p)
    (.neg (Subst.apply (Subst.lift (side 1)) q)))

def names (ps : List Sentence) : List Sentence :=
  .truth true :: .truth false :: ps.flatMap fun p =>
    (List.range (count p + 1)).flatMap fun k => [lower (component p k),upper (component p k)]

def project (ps : List Sentence) : List Sentence :=
  (names ps).flatMap fun p => (names ps).map (diff p)

def Sub (s t : F → Prop) := ∀ z, s z → t z

/-- The smallest named segment containing x. Applied to complements
this also gives the largest named segment missing x. -/
private theorem tight (is : List I) (s : I → F → Prop) (x : F)
    (chain : ∀ i ∈ is, ∀ j ∈ is, Sub (s i) (s j) ∨ Sub (s j) (s i))
    (existsAt : ∃ i ∈ is, s i x) :
    ∃ i ∈ is, s i x ∧ ∀ j ∈ is, s j x → Sub (s i) (s j) := by
  induction is with
  | nil => simp at existsAt
  | cons a is ih =>
    by_cases win : s a x ∧ ∀ j ∈ is, s j x → Sub (s a) (s j)
    · refine ⟨a,.head _,win.1,?_⟩
      exact List.forall_mem_cons.mpr ⟨fun _ _ h => h,win.2⟩
    have rest : ∃ i ∈ is, s i x := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨i,m,h⟩ := existsAt
      rcases List.mem_cons.mp m with rfl|u
      · exact win ⟨h,fun j k b => False.elim (bad ⟨j,k,b⟩)⟩
      exact bad ⟨i,u,h⟩
    obtain ⟨i,m,h,u⟩ := ih (fun i m j n => chain i (.tail _ m) j (.tail _ n)) rest
    refine ⟨i,.tail _ m,h,List.forall_mem_cons.mpr ⟨?_,u⟩⟩
    intro hx
    apply (chain i (.tail _ m) a (.head _)).resolve_right
    exact fun sub => win ⟨hx,fun j n k z hz => u j n k z (sub z hz)⟩

/-- The difference of these two names is a single cell of the finite
chain. Every point of its counterpart realizes the same membership
pattern in the second family. Equal names need not be removed. -/
private theorem cell (is : List I) (s t : I → F → Prop) (x : F)
    (chain : ∀ i ∈ is, ∀ j ∈ is, Sub (s i) (s j) ∨ Sub (s j) (s i))
    (full : ∃ i ∈ is, s i x) (empty : ∃ i ∈ is, ¬s i x)
    (same : ∀ i ∈ is, ∀ j ∈ is, (∃ z, s i z ∧ ¬s j z) ↔ ∃ z, t i z ∧ ¬t j z) :
    ∃ y, ∀ i ∈ is, s i x ↔ t i y := by
  have keep (i : I) (hi : i ∈ is) (j : I) (hj : j ∈ is) (h : Sub (s i) (s j)) :
      Sub (t i) (t j) := by
    intro y m
    apply Classical.byContradiction
    intro n
    obtain ⟨z,b,c⟩ := (same i hi j hj).mpr ⟨y,m,n⟩
    exact c (h z b)
  obtain ⟨u,hu,ux,top⟩ := tight is s x chain full
  obtain ⟨l,hl,lx,bot⟩ := tight is (fun i z => ¬s i z) x
    (fun i m j n => (chain j n i m).imp (fun h z => mt (h z)) (fun h z => mt (h z))) empty
  obtain ⟨y,uy,ly⟩ := (same u hu l hl).mp ⟨x,ux,lx⟩
  refine ⟨y,fun i m => ⟨fun h => keep u hu i m (top i m h) y uy,?_⟩⟩
  intro a
  exact Classical.byContradiction fun b =>
    ly (keep i m l hl (fun z h => Classical.byContradiction fun c => bot i m b z c h) y a)

variable [Lean.Grind.Field F] [LT F]

theorem diff_iff (e f : Env F) (p q : Sentence) :
    (diff p q).holds (ops F) (pair e f) ↔ ∃ z, line e p z ∧ ¬line f q z := by
  have left : Subst.Realizes (side 0) (pair e f) e := by
    intro l i j
    simp [side,Term.eval,pair]
  have right : Subst.Realizes (side 1) (pair e f) f := by
    intro l i j
    simp [side,Term.eval,pair,show (2*l+1)%2 = 1 by omega,show (2*l+1)/2 = l by omega]
  rw [diff,one]
  apply exists_congr
  intro z
  exact and_congr (Subst.holds (Subst.extend_ok left (k:=1) (d:=1) (fun _ _ => z)) p)
    (not_congr (Subst.holds (Subst.extend_ok right (k:=1) (d:=1) (fun _ _ => z)) q))

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F]

private theorem initial (ps : List Sentence) (e : Env F) (p : Sentence) (hp : p ∈ names ps)
    (x y : F) (xy : x ≤ y) (h : line e p y) : line e p x := by
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,_,n⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl
  · rw [lower_iff] at h ⊢
    exact fun ⟨z,zx,t⟩ => h ⟨z,le_trans zx xy,t⟩
  rw [upper_iff] at h ⊢
  obtain ⟨z,yz,t⟩ := h
  exact ⟨z,le_trans xy yz,t⟩

private theorem comparable (ps : List Sentence) (e f : Env F) (p q : Sentence)
    (hp : p ∈ names ps) (hq : q ∈ names ps) :
    Sub (line e p) (line f q) ∨ Sub (line f q) (line e p) := by
  by_cases h : Sub (line e p) (line f q)
  · exact .inl h
  right
  intro x hx
  apply Classical.byContradiction
  intro b
  apply h
  intro y hy
  rcases (show x ≤ y ∨ y ≤ x from le_total) with a|a
  · exact False.elim (b (initial ps e _ hp x y a hy))
  exact initial ps f _ hq y x a hx

variable [Lean.Grind.OrderedRing F]

theorem transfer (iv : P.IVT F) (ps : List Sentence) (is : List I) (e f : I → Env F)
    (same : ∀ i ∈ is, ∀ j ∈ is, ∀ p ∈ project ps,
      p.holds (ops F) (pair (e i) (e j)) ↔ p.holds (ops F) (pair (f i) (f j))) (x : F) :
    ∃ y, ∀ i ∈ is, ∀ p ∈ ps,
      p.holds (ops F) (withOne x (e i)) ↔ p.holds (ops F) (withOne y (f i)) := by
  cases is with
  | nil => exact ⟨x,by simp⟩
  | cons a rest =>
    let rows := a::rest
    let labels := rows.flatMap fun i => (names ps).map (Prod.mk i)
    let value := fun (v : I → Env F) (r : I × Sentence) => line (v r.1) r.2
    have valid (i : I) (p : Sentence) : (i,p) ∈ labels ↔ i ∈ rows ∧ p ∈ names ps := by
      simp [labels]
    have chain (r : I × Sentence) (hr : r ∈ labels) (s : I × Sentence) (hs : s ∈ labels) :=
      comparable ps (e r.1) (e s.1) r.2 s.2 ((valid _ _).mp hr).2 ((valid _ _).mp hs).2
    have all : ∃ r ∈ labels, value e r x :=
      ⟨(a,.truth true),(valid _ _).mpr ⟨.head _,.head _⟩,rfl⟩
    have none : ∃ r ∈ labels, ¬value e r x :=
      ⟨(a,.truth false),(valid _ _).mpr ⟨.head _,.tail _ (.head _)⟩,by exact Bool.noConfusion⟩
    have tests (r : I × Sentence) (hr : r ∈ labels) (s : I × Sentence) (hs : s ∈ labels) :
        (∃ z, value e r z ∧ ¬value e s z) ↔ ∃ z, value f r z ∧ ¬value f s z := by
      obtain ⟨i,p⟩ := r
      obtain ⟨j,q⟩ := s
      obtain ⟨m,u⟩ := (valid _ _).mp hr
      obtain ⟨n,v⟩ := (valid _ _).mp hs
      have mem : diff p q ∈ project ps :=
        List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr ⟨_,v,rfl⟩⟩
      exact (diff_iff (e i) (e j) p q).symm.trans
        ((same i m j n _ mem).trans (diff_iff (f i) (f j) p q))
    obtain ⟨y,agree⟩ := cell labels (value e) (value f) x chain all none tests
    refine ⟨y,fun i m p u => ?_⟩
    apply (cover iv (e i) p x).trans
    apply Iff.trans _ (cover iv (f i) p y).symm
    apply exists_congr
    intro k
    apply and_congr_right
    intro h
    have mem (q : Sentence) (v : q ∈ [lower (component p k),upper (component p k)]) :
        (i,q) ∈ labels :=
      (valid _ _).mpr ⟨m,.tail _ (.tail _ (List.mem_flatMap.mpr ⟨_,u,
        List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),v⟩⟩))⟩
    exact and_congr (agree _ (mem _ (.tail _ (.head _))))
      (not_congr (agree _ (mem _ (.head _))))

end EH26.Frame.Pure46
