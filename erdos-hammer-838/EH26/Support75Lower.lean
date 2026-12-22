module

public import EH26.Support75Valued
public import EH26.Word53Patterns

/-! Indexed elimination and the polynomial tests of `Word53.lower`.
An atom of a paired key reads its left key at even depths and its right
key at odd depths. Every lowered test then reads only cells allowed to
the source, after its index positions are filled. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Valued EH26.Valued.Indexed EH26.Trajectory

variable {P Q : Rule} {A B : Type}

/-- The rule of a key: a base key reads S, a pair reads its parts. -/
def keyRule (S : Rule) : Key A → Rule
  | .base _ => S
  | .pair _ l r => fun d i j => if d % 2 = 0 then keyRule S l (d/2) i j else keyRule S r (d/2) i j

/-- Atoms of an indexed body read their key below the d.f open scalars. -/
def BodyIn (S : Rule) (d : Depth) : Index A B Formula → Prop
  | .literal _ | .guard _ _ => True
  | .atom a _ p => FormIn (deep d.f (keyRule S a)) p
  | .neg p | .block _ p => BodyIn S d p
  | .both p q => BodyIn S d p ∧ BodyIn S d q

/-- Source atoms read S below the open field scalars. -/
def SrcIn (S : Rule) (d : Depth) : Source A B → Prop
  | .literal _ | .guard _ _ => True
  | .atom _ _ p => FormIn (deep d.f S) p
  | .neg p | .block _ p => SrcIn S d p
  | .both p q => SrcIn S d p ∧ SrcIn S d q
  | .scalar k p => SrcIn S (d.more k) p

def NameIn (S : Rule) (d : Depth) (s : Name A) : Prop := FormIn (deep d.f (keyRule S s.key)) s.body

variable {S : Rule} {K : Rule}

/-! Renamings used by line segments, nearness and placement. -/

theorem use_field_ren {m n i : Nat} (hm : 1 ≤ m) (hi : i < n) :
    RenOK (deep m K) (deep (m+n-1) K) (fun j => match j with | 0 => i | j+1 => j+n) := by
  intro d a b
  apply deep_ren
  intro d' le
  cases d' with
  | zero => exact absurd le (by simp only; omega)
  | succ d' =>
    simp only at le ⊢
    omega

theorem use_field_in {m n i : Nat} (hm : 1 ≤ m) (hi : i < n) {p : Formula}
    (h : FormIn (deep m K) p) : FormIn (deep (m+n-1) K) (use .field i n p) :=
  FormIn.rename (use_field_ren hm hi) h

theorem use_group_in {m n i : Nat} {p : Formula} (h : FormIn (deep m K) p) :
    FormIn (deep m K) (use .group i n p) :=
  FormIn.rename (fun _ _ _ x => x) h

theorem changes_in {p q : Formula} (hp : FormIn P p) (hq : FormIn P q) :
    FormIn P (changes p q) := ⟨⟨hp,hq⟩,⟨hp,hq⟩⟩

theorem le01_field_in {m : Nat} (hm : 2 ≤ m) : FormIn (deep m K) (le01 .field) :=
  ⟨deep_low (by omega),deep_low (by omega)⟩

theorem le01_group_in : FormIn P (le01 .group) := ⟨trivial,trivial⟩

theorem segment_in (k : Kind) {m : Nat} (hm : k = .field → 1 ≤ m) {p : Formula}
    (h : FormIn (deep m K) p) (n : Nat) : FormIn (deep m K) (segment k p n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases k with
    | field =>
      have hm := hm rfl
      show FormIn (deep 1 (deep m K)) _
      rw [deep_deep]
      refine ⟨⟨deep_low (by omega),deep_low (by omega)⟩,?_⟩
      show FormIn (deep 1 (deep (m+1) K)) _
      rw [deep_deep]
      refine ⟨le01_field_in (by omega),?_,?_⟩
      · have a := use_field_in (n := 3) (i := 0) hm (by omega) h
        have b := use_field_in (n := 3) (i := 1) hm (by omega) h
        rw [show m+3-1 = m+1+1 by omega] at a b
        exact changes_in a b
      · have c := use_field_in (n := 3) (i := 0) hm (by omega) ih
        rwa [show m+3-1 = m+1+1 by omega] at c
    | group =>
      exact ⟨le01_group_in,le01_group_in,changes_in (use_group_in h) (use_group_in h),use_group_in ih⟩

theorem names_in (k : Kind) {d : Depth} (hm : k = .field → 1 ≤ d.f) {p : Body A B}
    (h : BodyIn S d p) : ∀ s ∈ names k p, NameIn S d s := by
  induction p with
  | literal | guard => exact fun _ m => nomatch m
  | atom a args q =>
    intro s m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact segment_in k hm h i
  | neg p ih | block _ p ih => exact ih h
  | both p q ih jh =>
    intro s m
    rcases List.mem_append.mp m with m | m
    · exact ih h.1 s m
    · exact jh h.2 s m

theorem place_in {d : Depth} (z : Bool) (n : Nat) (l r : Key A) {p : Formula}
    (h : FormIn (deep d.f (keyRule S (if z then r else l))) p) :
    FormIn (deep d.f (keyRule S (.pair n l r))) (place d z p) := by
  refine FormIn.rename ?_ h
  intro e a b he
  by_cases lt : e < d.f
  · rw [lift_lt lt]
    exact deep_low lt
  · rw [lift_ge (by omega)]
    intro le
    have he := he (by omega)
    rw [show side z (e-d.f) + d.f - d.f = side z (e-d.f) by omega]
    cases z with
    | false =>
      simp only [side,keyRule,Bool.false_eq_true,if_false] at he ⊢
      rw [if_pos (by omega),show 2*(e-d.f)/2 = e-d.f by omega]
      exact he
    | true =>
      simp only [side,keyRule,if_true] at he ⊢
      rw [if_neg (by omega),show (2*(e-d.f)+1)/2 = e-d.f by omega]
      exact he

theorem near_in (k : Kind) {d : Depth} {s p : Formula}
    (hs : FormIn (deep (d.more k).f K) s) (hp : FormIn (deep (d.more k).f K) p) :
    FormIn (deep d.f K) (near k s p) := by
  cases k with
  | field =>
    have hs : FormIn (deep (d.f+1) K) s := hs
    have hp : FormIn (deep (d.f+1) K) p := hp
    show FormIn (deep 1 (deep d.f K)) _
    rw [deep_deep]
    refine ⟨hs,?_⟩
    show FormIn (deep 1 (deep (d.f+1) K)) _
    rw [deep_deep]
    refine ⟨le01_field_in (by omega),?_,?_⟩
    · have a := use_field_in (n := 2) (i := 0) (by omega) (by omega) hs
      rwa [show d.f+1+2-1 = d.f+1+1 by omega] at a
    · have a := use_field_in (n := 2) (i := 0) (by omega) (by omega) hp
      rwa [show d.f+1+2-1 = d.f+1+1 by omega] at a
  | group => exact ⟨hs,le01_group_in,use_group_in hs,use_group_in hp⟩

theorem replace_in {d : Depth} (k : Kind) {s : Name A} (hs : NameIn S (d.more k) s) (l : Nat)
    {p : Body A B} (h : BodyIn S (d.more k) p) : BodyIn S d (replace d k s l p) := by
  induction p generalizing l with
  | literal | guard => trivial
  | atom a xs q =>
    exact near_in k (place_in false _ _ _ hs) (place_in true _ _ _ h)
  | neg p ih => exact ih l h
  | block n p ih => exact ih (n+l) h
  | both p q ih jh => exact ⟨ih l h.1,jh l h.2⟩

theorem bind_kind_in (k : Kind) {d : Depth} {p : Formula} (h : FormIn (deep (d.more k).f K) p) :
    FormIn (deep d.f K) (Valued.bind k p) := by
  cases k with
  | field =>
    show FormIn (deep 1 (deep d.f K)) p
    rwa [deep_deep]
  | group => exact h

theorem ichoose_in {d : Depth} (k : Kind) {p : Body A B} {s : Name A} (hs : NameIn S (d.more k) s)
    (h : BodyIn S (d.more k) p) : BodyIn S d (Indexed.choose d k p s) :=
  ⟨bind_kind_in k hs,replace_in k hs 0 h⟩

theorem any_in {d : Depth} {T : Type} (ts : List T) (f : T → Body A B)
    (h : ∀ t ∈ ts, BodyIn S d (f t)) : BodyIn S d (Index.any ts f) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h t (.head _),ih fun u m => h u (.tail _ m)⟩

theorem iproject_in (seed : A) {d : Depth} (k : Kind) {p : Body A B} (h : BodyIn S (d.more k) p) :
    BodyIn S d (Indexed.project seed d k p) := by
  apply any_in
  intro s m
  apply ichoose_in k _ h
  cases m with
  | head => trivial
  | tail _ m =>
    refine names_in k ?_ h s m
    intro e
    subst e
    show 1 ≤ d.f + 1
    omega

/-- Indexed elimination keeps every atom in the source's cells. -/
theorem eliminate_in (seed : A) {d : Depth} {p : Source A B} (h : SrcIn S d p) :
    BodyIn S d (p.eliminate seed d) := by
  induction p generalizing d with
  | literal | guard => trivial
  | atom a is q => exact h
  | neg p ih | block _ p ih => exact ih h
  | both p q ih jh => exact ⟨ih h.1,jh h.2⟩
  | scalar k p ih => exact iproject_in seed k (ih h)

/-! Filling index positions. -/

/-- Read rule of a tape: rows are filled by indices and do not matter. -/
abbrev Cells (T : Nat → Nat → Prop) : Rule := fun d _ j => T d j

theorem project_map (T : Nat → Nat → Prop) (a : Key Unit) (is : List Nat) :
    Map (keyRule (Cells T) a) (Cells T) (Frame.Word53.project a is) := by
  induction a generalizing is with
  | base u =>
    intro d i j h
    unfold Frame.Word53.project
    split
    · exact h
    · trivial
  | pair n l r ih jh =>
    intro d i j h
    unfold Frame.Word53.project zip
    simp only [keyRule] at h
    split
    · rw [if_pos (by assumption)] at h
      exact ih _ _ _ _ h
    · rw [if_neg (by assumption)] at h
      exact jh _ _ _ _ h

/-- **Support of elimination.** If every source atom reads only cells
allowed by T (below its own scalar binders), then every polynomial test
produced by `Word53.lower` reads only cells allowed by T. -/
theorem lowered_in {C : Type} (T : Nat → Nat → Prop) {p : Frame.Word53.Source C}
    (h : SrcIn (Cells T) ⟨0,0⟩ p) : ∀ q ∈ Frame.Word53.lower p, TermIn (Cells T) q.2 := by
  have hb := eliminate_in () h
  unfold Frame.Word53.lower Source.compile
  generalize p.eliminate () ⟨0,0⟩ = b at hb
  induction b with
  | literal | guard => exact fun _ m => nomatch m
  | atom a is t =>
    intro q m
    simp only [encode,Frame.Word53.gather,Frame.Word53.testsFor,List.mem_flatMap,
      List.mem_map] at m
    obtain ⟨_,_,is',_,x,xm,rfl⟩ := m
    have hx := observations_in (P := keyRule (Cells T) a) (by simpa [BodyIn,deep_zero] using hb) x xm
    exact hx.subst (project_map T a is')
  | neg p ih | block _ p ih => exact ih hb
  | both p q ih jh =>
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact ih hb.1 x m
    · exact jh hb.2 x m

end EH26.Support75
