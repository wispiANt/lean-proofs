module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Transversals.Clauses
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section

-- ClauseCover
section
/-
The four-label graph operation of "Linear transversals via nested blocks".
This file builds the actual graph on labelled vertices and proves its
upper bound, the equality condition, and the lift from a valid record.
The input to the charging theorem consists of the old induced bounds,
the cover data and the frequencies after rounding the clause distributions.
It does not assume any structural description of the new independent sets.
-/

open Finset
namespace ShortClauses
variable {V A C D B R : Type}

/-- Each new label is a star or the index of a literal in the block's clause. -/
abbrev Label := Option (Fin 3)

/-- V denotes old vertices, A ground copies, C units, D permanent block
numbers and B bit addresses. A tag at a ground copy means it is about to
be checked as part of the indicated unit and block. The mask of a unit
here only lists sites of its own type. -/
structure Rules (V A C D B : Type) where
  atom : V → A
  side : A → Bool
  tag : A → Option (C × D)
  clause : C → D → Fin 3 → B × Bool
  marked : C → V → Prop

namespace Rules
variable (L : Rules V A C D B)

def Accepts (m : B → Bool) (c : C) (d : D) : Prop :=
  ∃ j, m (L.clause c d j).1 = (L.clause c d j).2

abbrev Vertex := {x : V × Label // L.tag (L.atom x.1) = none → x.2 = none}

def orig (x : L.Vertex) := x.val.1
def lab (x : L.Vertex) := x.val.2
def face (x : L.Vertex) := L.side (L.atom (L.orig x))
def atBlock (x : L.Vertex) (c : C) (d : D) : Prop :=
  L.tag (L.atom (L.orig x)) = some (c,d)

def assertsBit (x : L.Vertex) (b : B) (v : Bool) : Prop :=
  ∃ c d j, L.atBlock x c d ∧ L.lab x = some j ∧ L.clause c d j = (b,v)

/-- Join the copies within a ground copy, demand the same label across
a tested block, forbid opposite claims, and implement the star masks. -/
def blocked (x y : L.Vertex) : Prop :=
  (L.atom (L.orig x) = L.atom (L.orig y) ∧ L.lab x ≠ L.lab y) ∨
  (L.face x ≠ L.face y ∧
   ((∃ c d, L.atBlock x c d ∧ L.atBlock y c d ∧ L.lab x ≠ L.lab y) ∨
    (∃ b p q, L.assertsBit x b p ∧ L.assertsBit y b q ∧ p ≠ q) ∨
    (∃ c d, L.atBlock x c d ∧ L.lab x = none ∧ L.marked c (L.orig y))))

def graph (G : SimpleGraph V) : SimpleGraph L.Vertex where
  Adj x y := G.Adj (L.orig x) (L.orig y) ∨ L.blocked x y ∨ L.blocked y x
  symm := by
    constructor
    rintro x y (h|h|h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := ⟨by
    intro x
    have h : ¬L.blocked x x := by simp [blocked]
    exact fun a => Or.elim a (G.loopless.irrefl _) (fun b => Or.elim b h h)⟩

variable {G : SimpleGraph V} (I : Finset L.Vertex)
  (ind : (L.graph G).IsIndepSet (↑I : Set L.Vertex))

open Classical in
noncomputable def decoded (b : B) : Bool :=
  decide (∃ x ∈ I, L.face x = false ∧ L.assertsBit x b true)

include ind

theorem no_edge {x y : L.Vertex} (hx : x ∈ I) (hy : y ∈ I) :
    ¬ (L.graph G).Adj x y := by
  by_cases eq : x = y
  · subst y
    exact (L.graph G).loopless.irrefl _
  exact ind hx hy eq

theorem project [DecidableEq V] :
    (I.image L.orig).card = I.card ∧ G.IsIndepSet (↑(I.image L.orig) : Set V) := by
  constructor
  · apply card_image_of_injOn
    intro x hx y hy same
    have eq : L.lab x = L.lab y := by
      by_contra ne
      exact L.no_edge I ind hx hy (Or.inr (Or.inl (Or.inl ⟨congrArg L.atom same,ne⟩)))
    exact Subtype.ext (Prod.ext same eq)
  · intro x hx y hy _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact fun a => L.no_edge I ind hu hv (Or.inl a)

/-- In every block with both newly checked sides occupied, a false
clause forces stars on those sides. -/
theorem stars {c : C} {d : D} (bad : ¬L.Accepts (L.decoded I) c d)
    {x y : L.Vertex} (hx : x ∈ I) (hy : y ∈ I) (sx : L.face x = false)
    (sy : L.face y = true) (tx : L.atBlock x c d) (ty : L.atBlock y c d) :
    L.lab x = none ∧ L.lab y = none := by
  classical
  have ne : L.face x ≠ L.face y := by simp [sx,sy]
  have same : L.lab x = L.lab y := by
    by_contra diff
    exact L.no_edge I ind hx hy
      (Or.inr (Or.inl (Or.inr ⟨ne,Or.inl ⟨c,d,tx,ty,diff⟩⟩)))
  rw [← same]
  cases lab : L.lab x with
  | none => exact ⟨rfl,rfl⟩
  | some j =>
    exfalso
    apply bad
    refine ⟨j,?_⟩
    cases lit : L.clause c d j with
    | mk b p =>
      cases p
      · apply Bool.eq_false_iff.mpr
        intro hb
        obtain ⟨z,hz,sz,claim⟩ := of_decide_eq_true hb
        have assertsBitY : L.assertsBit y b false := ⟨c,d,j,ty,same.symm.trans lab,lit⟩
        exact L.no_edge I ind hz hy
          (Or.inr (Or.inl (Or.inr ⟨by simp [sz,sy],
            Or.inr (Or.inl ⟨b,true,false,claim,assertsBitY,by decide⟩)⟩)))
      · exact decide_eq_true ⟨x,hx,sx,c,d,j,tx,lab,lit⟩

theorem missing {c : C} {d : D} (bad : ¬L.Accepts (L.decoded I) c d)
    {z : L.Vertex} (hz : z ∈ I) (mark : L.marked c (L.orig z)) :
    ∃ i : Bool, ∀ x ∈ I, L.atBlock x c d → L.face x ≠ i := by
  by_contra! h
  obtain ⟨x,hx,tx,sx⟩ := h false
  obtain ⟨y,hy,ty,sy⟩ := h true
  obtain ⟨lx,ly⟩ := L.stars I ind bad hx hy sx sy tx ty
  have same {u : L.Vertex} (hu : u ∈ I) (tu : L.atBlock u c d) (lu : L.lab u = none) :
      L.face u = L.face z := by
    by_contra dif
    exact L.no_edge I ind hu hz
      (Or.inr (Or.inl (Or.inr ⟨dif,Or.inr (Or.inr ⟨c,d,tu,lu,mark⟩)⟩)))
  have eq := (same hx tx lx).trans (same hy ty ly).symm
  simp [sx,sy] at eq

omit ind

/-- If all inactive senders have satisfying clauses under a single
assignment, a selection avoiding the active masks lifts with precisely
the same old vertices. Nothing is assumed about clauses at active rows. -/
theorem lift [DecidableEq V] (J : Finset V) (free : G.IsIndepSet (↑J : Set V))
    (active : C → Prop) (m : B → Bool)
    (sat : ∀ c, ¬active c → ∀ d, L.Accepts m c d)
    (avoid : ∀ c, active c → ∀ v ∈ J, ¬L.marked c v) :
    ∃ I : Finset L.Vertex, (L.graph G).IsIndepSet (↑I : Set L.Vertex) ∧
      I.image L.orig = J ∧ I.card = J.card := by
  classical
  let answer (c : C) (d : D) : Label :=
    if h : active c then none else some (Classical.choose (sat c h d))
  let pick (x : V) : L.Vertex :=
    ⟨(x, (L.tag (L.atom x)).bind (fun t => answer t.1 t.2)), by
      intro h
      change L.tag (L.atom x) = none at h
      simp only [h, Option.bind_none]⟩
  have original (v : V) : L.orig (pick v) = v := rfl
  have result {x : V} {c : C} {d : D} (h : L.atBlock (pick x) c d) :
      L.lab (pick x) = answer c d := by
    change L.tag (L.atom x) = some (c,d) at h
    change (L.tag (L.atom x)).bind _ = _
    rw [h]; rfl
  have agree {x : V} {b : B} {v : Bool} (say : L.assertsBit (pick x) b v) :
      m b = v := by
    obtain ⟨c,d,j,t,literal,eq⟩ := say
    rw [result t] at literal
    by_cases act : active c
    · simp [answer,act] at literal
    simp only [answer,dite_eq_right act,Option.some.injEq] at literal
    have correct := Classical.choose_spec (sat c act d)
    rw [literal,eq] at correct
    exact correct
  have safe {x y : V} (hy : y ∈ J) : ¬L.blocked (pick x) (pick y) := by
    rintro (⟨same,diff⟩|⟨_,⟨c,d,u,v,diff⟩|⟨b,p,q,u,v,diff⟩|⟨c,d,u,none',mark⟩⟩)
    · apply diff
      change L.atom x = L.atom y at same
      simp [lab,pick,same]
    · exact diff ((result u).trans (result v).symm)
    · exact diff ((agree u).symm.trans (agree v))
    · have act : active c := by
        by_contra no
        rw [result u] at none'
        simp [answer,no] at none'
      exact avoid c act y hy mark
  have independent : (L.graph G).IsIndepSet (↑(J.image pick) : Set L.Vertex) := by
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rintro (old|bad|bad)
    · exact free hu hv (fun eq => ne (congrArg pick eq)) old
    · exact safe hv bad
    · exact safe hu bad
  have proj : (J.image pick).image L.orig = J := by
    rw [image_image,show L.orig ∘ pick = id from funext original]
    exact image_id
  exact ⟨J.image pick,independent,proj,
    (L.project _ independent).1.symm.trans (congrArg Finset.card proj)⟩

/-- Only the sender of the type of a site is charged with that site.
The old upper bound on a block remains valid even when it is full of
previously checked copies. The extra loss requires an empty bare side. -/
structure Prices (G : SimpleGraph V) (R : Type) [DecidableEq V] [Fintype D]
    (s : C → ℕ) (target loss faults waste : ℕ) where
  bundle : R → C → Finset V
  record : (B → Bool) → R
  kept : R → Finset C
  portion : R → C → Finset V
  active : R → C → Prop
  block : C → D → Finset V
  rest : R → C → Finset V
  value : C → D → ℕ
  total : ∀ w, (∑ c ∈ kept w, s c) = target
  cover : ∀ w x, ∃ c ∈ kept w, x ∈ bundle w c ∨ x ∈ portion w c
  mark : ∀ w c x, x ∈ portion w c → active w c ∧ L.marked c x
  use : ∀ w c, active w c → c ∈ kept w
  pieces : ∀ w c, active w c → bundle w c ⊆ rest w c ∪ univ.biUnion (block c)
  frequency : ∀ m c, active (record m) c →
    ∃ bad : Finset D, faults ≤ bad.card ∧ ∀ d ∈ bad, ¬L.Accepts m c d
  capacity : ∀ w c (J : Finset V), G.IsIndepSet (↑J : Set V) → (J ∩ bundle w c).card ≤ s c
  small : ∀ w c, active w c → ∀ J : Finset V,
    G.IsIndepSet (↑J : Set V) → (J ∩ rest w c).card ≤ waste
  partSize : ∀ w c (J : Finset V), G.IsIndepSet (↑J : Set V) → (J ∩ portion w c).card ≤ waste
  blockBound : ∀ c d (J : Finset V), G.IsIndepSet (↑J : Set V) →
    (J ∩ block c d).card ≤ value c d
  sideBound : ∀ w c, active w c → ∀ d (J : Finset V), G.IsIndepSet (↑J : Set V) →
    (∃ i : Bool, ∀ v ∈ J, L.tag (L.atom v) = some (c,d) → L.side (L.atom v) ≠ i) →
    (J ∩ block c d).card + loss ≤ value c d
  subtotal : ∀ w c, active w c → (∑ d, value c d) ≤ s c
  slack : 2*waste < faults*loss

variable [DecidableEq V] [Fintype D] {s : C → ℕ} {target loss faults waste : ℕ}
    (P : L.Prices G R s target loss faults waste)

def enlarged (w : R) (c : C) := I.image L.orig ∩ (P.bundle w c ∪ P.portion w c)

include ind
theorem charge (c : C)
    (act : P.active (P.record (L.decoded I)) c)
    {z : L.Vertex} (hz : z ∈ I) (mark : L.marked c (L.orig z)) :
    (L.enlarged I P (P.record (L.decoded I)) c).card < s c := by
  classical
  let w := P.record (L.decoded I)
  let J := I.image L.orig
  have free : G.IsIndepSet (↑J : Set V) := (L.project I ind).2
  obtain ⟨bad,freq,fail⟩ := P.frequency _ c act
  let chunk := fun d => J ∩ P.block c d
  have bound (d : D) : (chunk d).card + (if d ∈ bad then loss else 0) ≤ P.value c d := by
    split
    next hd =>
      apply P.sideBound w c act d J free
      obtain ⟨i,missing⟩ := L.missing I ind (fail d hd) hz mark
      refine ⟨i,?_⟩
      intro v hv tag
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact missing y hy tag
    next => exact (Nat.add_zero _).le.trans (P.blockBound c d J free)
  have pay : (∑ d, (chunk d).card) + bad.card*loss ≤ s c := by
    have h := (sum_le_sum (s := univ) (fun d _ => bound d)).trans (P.subtotal w c act)
    rw [sum_add_distrib] at h
    simpa [sum_ite_mem] using h
  have sub : L.enlarged I P w c ⊆
      ((univ.biUnion chunk) ∪ (J ∩ P.rest w c)) ∪ (J ∩ P.portion w c) := by
    intro x h
    obtain ⟨inJ,u⟩ := mem_inter.mp h
    rcases mem_union.mp u with h|h
    · apply mem_union_left
      rcases mem_union.mp (P.pieces w c act h) with u|u
      · exact mem_union_right _ (mem_inter.mpr ⟨inJ,u⟩)
      obtain ⟨d,hd,part⟩ := mem_biUnion.mp u
      exact mem_union_left _ (mem_biUnion.mpr ⟨d,hd,mem_inter.mpr ⟨inJ,part⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨inJ,h⟩)
  have size : (L.enlarged I P w c).card ≤ (∑ d, (chunk d).card) + waste + waste :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le (P.small w c act J free)))
      (P.partSize w c J free)))
  have gap := P.slack.trans_le (Nat.mul_le_mul_right loss freq)
  exact lt_of_le_of_lt size (lt_of_lt_of_le (by omega) pay)

omit ind in
lemma avoids_part {w : R} {c : C} (clean : Disjoint (I.image L.orig) (P.portion w c)) :
    L.enlarged I P w c ⊆ I.image L.orig ∩ P.bundle w c := by
  intro x hx
  obtain ⟨sel,u⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨sel,(mem_union.mp u).resolve_right (disjoint_left.mp clean sel)⟩

theorem upper (c : C) :
    (L.enlarged I P (P.record (L.decoded I)) c).card ≤ s c := by
  let w := P.record (L.decoded I)
  by_cases clean : Disjoint (I.image L.orig) (P.portion w c)
  · exact (card_le_card (L.avoids_part I P clean)).trans
      (P.capacity w c _ (L.project I ind).2)
  obtain ⟨x,hx,hp⟩ := not_disjoint_iff.mp clean
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨active,mark⟩ := P.mark w c _ hp
  exact (L.charge I ind P c active hz mark).le

lemma count (w : R) :
    I.card ≤ ∑ c ∈ P.kept w, (L.enlarged I P w c).card := by
  have sub : I.image L.orig ⊆ (P.kept w).biUnion (L.enlarged I P w) := by
    intro x hx
    obtain ⟨c,hc,u⟩ := P.cover w x
    exact mem_biUnion.mpr ⟨c,hc,mem_inter.mpr ⟨hx,mem_union.mpr u⟩⟩
  exact (L.project I ind).1.symm.le.trans ((card_le_card sub).trans card_biUnion_le)

include P in
theorem selection_bound : I.card ≤ target := by
  let w := P.record (L.decoded I)
  exact (L.count I ind P w).trans
    ((sum_le_sum (fun c _ => L.upper I ind P c)).trans (P.total w).le)

omit ind in
include P in
theorem graph_bound [Finite L.Vertex] : (L.graph G).indepNum ≤ target := by
  obtain ⟨J,h⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := L.graph G)
  rw [← h.card_eq]
  exact L.selection_bound J h.isIndepSet P

/-- At equality every active mask is avoided, all kept units attain
their targets and no selected site lies outside the kept units. -/
theorem equality (attain : I.card = target) :
    let w := P.record (L.decoded I)
    (∀ c, P.active w c → ∀ z ∈ I, ¬L.marked c (L.orig z)) ∧
    (∀ c ∈ P.kept w, (I.image L.orig ∩ P.bundle w c).card = s c) ∧
    (∀ z ∈ I, ∃ c ∈ P.kept w, L.orig z ∈ P.bundle w c) := by
  intro w
  have tight (c : C) (hc : c ∈ P.kept w) : (L.enlarged I P w c).card = s c := by
    refine le_antisymm (L.upper I ind P c) (le_of_not_gt fun low => ?_)
    have lt : (∑ a ∈ P.kept w, (L.enlarged I P w a).card) < ∑ a ∈ P.kept w, s a :=
      sum_lt_sum (fun a _ => L.upper I ind P a) ⟨c,hc,low⟩
    exact lt.not_ge ((P.total w).le.trans (attain.ge.trans (L.count I ind P w)))
  have noMark (c : C) (act : P.active w c) (z : L.Vertex) (hz : z ∈ I)
      (hit : L.marked c (L.orig z)) : False :=
    (L.charge I ind P c act hz hit).ne (tight c (P.use w c act))
  have noPart (c : C) : Disjoint (I.image L.orig) (P.portion w c) := by
    refine disjoint_left.mpr ?_
    intro x hx part
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨act,mark⟩ := P.mark w c _ part
    exact noMark c act z hz mark
  refine ⟨noMark,?_,?_⟩
  · intro c hc
    exact le_antisymm (P.capacity w c _ (L.project I ind).2)
      ((tight c hc).symm.le.trans (card_le_card (L.avoids_part I P (noPart c))))
  · intro z hz
    obtain ⟨c,hc,here⟩ := P.cover w (L.orig z)
    exact ⟨c,hc,here.resolve_right (disjoint_left.mp (noPart c) (mem_image_of_mem _ hz))⟩

omit ind [DecidableEq V] [Fintype D]

/-- The arithmetic may use the smaller integer loss floor(a*s₀/3).
A missing side leaves at most .505 a*s₀, against a target of .99 a*s₀. -/
theorem one_side {a s₀ value selected : ℕ} (size : 200*selected ≤ 101*(a*s₀))
    (large : 99*(a*s₀) ≤ 100*value) :
    selected + a*s₀/3 ≤ value := by omega

/-- Here Q is the reciprocal of the gap ω, r the number of blocks
and n the volume of a unit. The permanent volume bound is weakened
to half. Both small contributions together are strictly affordable. -/
theorem room {Q a s₀ r n failures spare : ℕ} (enough : 12 ≤ a*s₀)
    (freq : r < 2*Q*failures) (volume : n ≤ 2*r*a)
    (small : 32*Q*spare ≤ n*s₀) :
    2*spare < failures*(a*s₀/3) := by
  have large : a*s₀ ≤ 4*(a*s₀/3) := by omega
  have fit : 32*Q*(2*spare) < 32*Q*(failures*(a*s₀/3)) := by
    calc
      _ = 2*(32*Q*spare) := by ring
      _ ≤ 2*(2*r*a*s₀) := Nat.mul_le_mul_left _ (small.trans (Nat.mul_le_mul_right _ volume))
      _ = r*(4*(a*s₀)) := by ring
      _ < (2*Q*failures)*(4*(a*s₀)) := Nat.mul_lt_mul_of_pos_right freq (by omega)
      _ ≤ (2*Q*failures)*(4*(4*(a*s₀/3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ large)
      _ = _ := by ring
  exact lt_of_not_ge (fun bad => fit.not_ge (Nat.mul_le_mul_left _ bad))

/-- Derive the sideBound hypothesis of Prices from the list of atoms
in a block and the count tagged on each side. Only the capacity of an
individual ground copy is needed in addition to the target lower bound. -/
theorem derive_sideBound [DecidableEq V] [DecidableEq A] (c : C) (d : D)
    {a s₀ value : ℕ} (X : Finset V) (J : Finset V)
    (large : 99*(a*s₀) ≤ 100*value)
    (atoms : (X.image L.atom).card ≤ a)
    (sideCount : ∀ i : Bool, ∃ E : Finset A, E ⊆ X.image L.atom ∧
      99*a ≤ 200*E.card ∧ ∀ x ∈ E, L.tag x = some (c,d) ∧ L.side x = i)
    (each : ∀ x : A, (J.filter (fun y => L.atom y = x)).card ≤ s₀)
    (missing : ∃ i : Bool, ∀ v ∈ J,
      L.tag (L.atom v) = some (c,d) → L.side (L.atom v) ≠ i) :
    (J ∩ X).card + a*s₀/3 ≤ value := by
  obtain ⟨i,empty⟩ := missing
  obtain ⟨E,sub,many,tag⟩ := sideCount i
  let Z := X.image L.atom \ E
  have maps : Set.MapsTo L.atom (↑(J ∩ X) : Set V) (↑Z : Set A) := by
    intro v hv
    obtain ⟨j,x⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨mem_image_of_mem L.atom x,?_⟩
    intro e
    exact empty v j (tag _ e).1 (tag _ e).2
  have vertices : (J ∩ X).card ≤ Z.card * s₀ := by
    calc
      _ = ∑ x ∈ Z, ((J ∩ X).filter (fun y => L.atom y = x)).card :=
        card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _x ∈ Z, s₀ := sum_le_sum fun x _ =>
        (card_le_card (filter_subset_filter _ inter_subset_left)).trans (each x)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have remaining : 200*Z.card ≤ 101*a := by
    unfold Z
    rw [card_sdiff_of_subset sub]
    omega
  apply one_side _ large
  calc
    _ ≤ 200*(Z.card*s₀) := Nat.mul_le_mul_left _ vertices
    _ = 200*Z.card*s₀ := (Nat.mul_assoc _ _ _).symm
    _ ≤ 101*a*s₀ := Nat.mul_le_mul_right _ remaining
    _ = _ := Nat.mul_assoc _ _ _

end Rules
end ShortClauses
end

-- CapBase
section
namespace Slots
open Finset ShortClauses
open scoped Classical

structure Stock (A Y : Type) (col : A → Y) (s L : ℕ) (bad : Finset A → Prop) where
  graph : Bool → SimpleGraph A
  proper : ∀ b x y, (graph b).Adj x y → col x ≠ col y
  cap : ∀ b, (graph b).indepNum ≤ s - b.toNat
  sturdy : ∀ b E, ¬bad E → ∀ M : Finset A, M.card ≤ 2*L →
    ∃ J : Finset A, (graph b).IsIndepSet (↑J : Set A) ∧ J.card = s - b.toNat ∧
      ∀ x ∈ J, x ∉ E ∧ x ∉ M

def Safe {X : Type} (G : SimpleGraph X) (J : Finset X) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y

theorem Safe.ind {X : Type} {G : SimpleGraph X} {J : Finset X} (h : Safe G J) :
    G.IsIndepSet (↑J : Set X) := fun _ hx _ hy _ => h _ hx _ hy

theorem safe_of_ind {X : Type} {G : SimpleGraph X} {J : Finset X}
    (h : G.IsIndepSet (↑J : Set X)) : Safe G J :=
  fun _ hx _ hy e => h hx hy e.ne e

variable {A Y P X : Type} {col : A → Y} {ty : X → Y} {s L t : ℕ}

/-- A graph with latent slots. Ordinary vertices have unit weight and slots can
carry a weight of up to four per unblocked position. -/
structure Frame (A Y P X : Type) [Fintype A] [Fintype P] (col : A → Y) (ty : X → Y) (s L t : ℕ) where
  graph : SimpleGraph X
  touch : X → P → A → Prop
  proper : ∀ x y, graph.Adj x y → ty x ≠ ty y
  colored : ∀ x p a, touch x p a → ty x ≠ col a
  upper : ∀ (I : Finset X), Safe graph I →
    ∀ w : P → A → ℕ, (∀ p a, w p a ≤ 4) →
    (∀ p, ∑ a, w p a ≤ s) →
    (∀ x ∈ I, ∀ p a, touch x p a → w p a = 0) →
    I.card + ∑ p, ∑ a, w p a ≤ t

namespace Frame
variable [Fintype A] [Fintype P] (F : Frame A Y P X col ty s L t)

structure Ready (E : Finset (P ⊕ X)) (I : Finset X) (U : Finset P) : Prop where
  safe : Safe F.graph I
  size : I.card + U.card * s = t
  clean : ∀ x ∈ I, Sum.inr x ∉ E
  exists_slot : ∀ p ∈ U, Sum.inl p ∉ E
  width : ∀ p ∈ U, ∃ M : Finset A, M.card ≤ L ∧ ∀ x ∈ I, ∀ a, F.touch x p a → a ∈ M

def success (E : Finset (P ⊕ X)) : Prop := ∃ I U, F.Ready E I U

theorem success_mono {E E' : Finset (P ⊕ X)} (h : E ⊆ E')
    (ok : F.success E') : F.success E := by
  obtain ⟨I,U,J⟩ := ok
  exact ⟨I,U,J.safe,J.size,fun x hx d => J.clean x hx (h d),
    fun p hp d => J.exists_slot p hp (h d),J.width⟩

end Frame
end Slots
end

-- Operation
section
/-
The finite graph operation, after the common table test is supplied.
The input graph includes the edges of every schedule. The hypotheses
refer to the old graph, its ground copies, layout and clause distributions.
The conclusion constructs a single new graph, bounds its independence
number, proves rigidity at equality, and lifts every honest selection.
-/

open Finset
namespace ShortClauses
open Frequencies
open scoped Classical
variable {V A C D B R I : Type} [DecidableEq V] [DecidableEq A] [Fintype D]
    (L : Rules V A C D B)

/-- A record specifies the surviving units and the portion assigned
to each sender after restricting to its type. Small capacities are
measured in vertices of independent sets of the old graph. -/
structure Layout (G : SimpleGraph V) (R : Type)
    (s : C → ℕ) (target a s₀ n Q waste : ℕ) where
  bundle : R → C → Finset V
  record : (B → Bool) → R
  kept : R → Finset C
  portion : R → C → Finset V
  active : R → C → Prop
  block : C → D → Finset V
  rest : R → C → Finset V
  value : C → D → ℕ
  total : ∀ w, (∑ c ∈ kept w, s c) = target
  cover : ∀ w x, ∃ c ∈ kept w, x ∈ bundle w c ∨ x ∈ portion w c
  mark : ∀ w c x, x ∈ portion w c → active w c ∧ L.marked c x
  use : ∀ w c, active w c → c ∈ kept w
  pieces : ∀ w c, active w c → bundle w c ⊆ rest w c ∪ univ.biUnion (block c)
  capacity : ∀ w c (J : Finset V), G.IsIndepSet (↑J : Set V) → (J ∩ bundle w c).card ≤ s c
  small : ∀ w c, active w c → ∀ J : Finset V,
    G.IsIndepSet (↑J : Set V) → (J ∩ rest w c).card ≤ waste
  partSize : ∀ w c (J : Finset V), G.IsIndepSet (↑J : Set V) → (J ∩ portion w c).card ≤ waste
  blockBound : ∀ c d (J : Finset V), G.IsIndepSet (↑J : Set V) →
    (J ∩ block c d).card ≤ value c d
  subtotal : ∀ w c, active w c → (∑ d, value c d) ≤ s c
  ground : ∀ J : Finset V, G.IsIndepSet (↑J : Set V) →
    ∀ x : A, (J.filter (fun y => L.atom y = x)).card ≤ s₀
  types : ∀ w c, active w c → ∀ d,
    99*(a*s₀) ≤ 100*value c d ∧ ((block c d).image L.atom).card ≤ a ∧
     ∀ i : Bool, ∃ E : Finset A, E ⊆ (block c d).image L.atom ∧
       99*a ≤ 200*E.card ∧ ∀ x ∈ E, L.tag x = some (c,d) ∧ L.side x = i
  enough : 12 ≤ a*s₀
  volume : n ≤ 2*Fintype.card D*a
  pay : 32*Q*waste ≤ n*s₀

/-- The clause field preinstalled in L is ignored. Every sender
receives its permanent physical clauses once and for all. -/
def assign (test : C → D → Clause B) : Rules V A C D B :=
  { L with clause := test }

variable {G : SimpleGraph V} {s : C → ℕ} {target a s₀ n Q waste : ℕ}

/-- One instance of the finite graph lemma. Q is the reciprocal of
the rejection gap. No decoding guarantee for inactive senders is used. -/
theorem graph_operation [Finite V] [Fintype I] (P : Layout L G R s target a s₀ n Q waste)
    (μ : C → I → ℝ) (q : C → I → Clause B)
    (mass : ∀ c, ∑ i, μ c i = 1) (pos : ∀ c i, 0 ≤ μ c i)
    (qp : 0 < Q) (supportSize : ∀ c, 2 * Q * (support (μ c)).card < Fintype.card D)
    (honest : ∀ w, ∃ m : B → Bool, ∀ c, ¬P.active w c → ∀ i, 0 < μ c i → Holds m (q c i))
    (reject : ∀ m c, P.active (P.record m) c →
       1 / (Q : ℝ) ≤ ∑ i ∈ univ.filter (fun i => ¬Holds m (q c i)), μ c i) :
    ∃ test : C → D → Clause B, let T := assign L test;
      (T.graph G).indepNum ≤ target ∧
      (∀ w (J : Finset V), G.IsIndepSet (↑J : Set V) →
        (∀ c, P.active w c → ∀ v ∈ J, ¬ T.marked c v) →
        ∃ I : Finset T.Vertex, (T.graph G).IsIndepSet (↑I : Set T.Vertex) ∧
          I.image T.orig = J ∧ I.card = J.card) ∧
      (∀ I : Finset T.Vertex, (T.graph G).IsIndepSet (↑I : Set T.Vertex) → I.card = target →
        let w := P.record (T.decoded I)
        (∀ c, P.active w c → ∀ z ∈ I, ¬T.marked c (T.orig z)) ∧
        (∀ c ∈ P.kept w, (I.image T.orig ∩ P.bundle w c).card = s c) ∧
        (∀ z ∈ I, ∃ c ∈ P.kept w, T.orig z ∈ P.bundle w c)) := by
  obtain ⟨test,faults,freq,pass,fail⟩ :=
    install (D := D) μ q mass pos (fun m => P.active (P.record m)) Q qp supportSize reject
  let T := assign L test
  let Z : T.Prices G R s target (a*s₀/3) faults waste := {
    bundle := P.bundle
    record := P.record
    kept := P.kept
    portion := P.portion
    active := P.active
    block := P.block
    rest := P.rest
    value := P.value
    total := P.total
    cover := P.cover
    mark := P.mark
    use := P.use
    pieces := P.pieces
    frequency := fail
    capacity := P.capacity
    small := P.small
    partSize := P.partSize
    blockBound := P.blockBound
    sideBound := by
      intro w c ac d J ind mis
      obtain ⟨large,atoms,sides⟩ := P.types w c ac d
      exact T.derive_sideBound c d (P.block c d) J large atoms sides (P.ground J ind) mis
    subtotal := P.subtotal
    slack := Rules.room P.enough freq P.volume P.pay
  }
  refine ⟨test, T.graph_bound Z,?_,?_⟩
  · intro w J free avoid
    obtain ⟨m,hm⟩ := honest w
    exact T.lift J free (P.active w) m (fun c off => pass m c (hm c off)) avoid
  · intro I ind full
    exact T.equality I ind Z full

end ShortClauses
end

-- SampleFault
section
namespace Slots
open Finset ShortClauses
open scoped Classical
noncomputable section

variable {C D A : Type}

abbrev Growth (V : C → Prop) (D A : Type) :=
  (({c // ¬V c} × D) × A) ⊕ ({c // V c} × D × A × Label)

def project (V : C → Prop) (c : C) (d : D) (l : Label) (a : A) : Growth V D A :=
  if h : V c then .inr (⟨c,h⟩,d,a,l) else .inl ((⟨c,h⟩,d),a)

def subLoss [Fintype A] (V : C → Prop) (E : Finset (Growth V D A))
    (c : C) (d : D) (l : Label) : Finset A :=
  univ.filter fun a => project V c d l a ∈ E

@[simp] theorem mem_subLoss [Fintype A] {V : C → Prop} {E : Finset (Growth V D A)}
    {c : C} {d : D} {l : Label} {a : A} :
    a ∈ subLoss V E c d l ↔ project V c d l a ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

def faulty [Fintype C] [Fintype A] (V : C → Prop) (D : Type) (L : ℕ)
    (bad : Finset A → Prop) (E : Finset (Growth V D A)) : Prop :=
  L < (univ.filter fun c => ∃ d : D, ∃ l : Label, bad (subLoss V E c d l)).card

end
end Slots
end
