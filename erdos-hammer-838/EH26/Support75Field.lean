module

public import EH26.Support75Syntax

/-! Field elimination introduces no coordinate. Every polynomial asked by
the compiled sign tree of a sentence is built by ring operations from
the sentence's terms; projection removes depth 0 and lowers the rest. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field

variable {P Q : Rule} {A B : Type}

/-- Every asked polynomial is allowed and every leaf satisfies R. -/
def TreeIn (P : Rule) (R : A → Prop) : Tree A → Prop
  | .leaf a => R a
  | .ask p f => TermIn P p ∧ ∀ s, TreeIn P R (f s)

abbrev any (_ : A) : Prop := True

def TestsIn (P : Rule) (c : Tests Term) : Prop := ∀ x ∈ c, ListIn P x.1

theorem plus_in {a b : Term} (ha : TermIn P a) (hb : TermIn P b) : TermIn P (plus a b) := by
  unfold plus
  split <;> (try split) <;> simp_all [TermIn]

theorem times_in {a b : Term} (ha : TermIn P a) (hb : TermIn P b) : TermIn P (times a b) := by
  unfold times
  split <;> (try split) <;> (try split) <;> simp_all [TermIn]

theorem branch_in {p : Term} {next : Sign → Tree A} {R : A → Prop} (hp : TermIn P p)
    (h : ∀ s, TreeIn P R (next s)) : TreeIn P R (Tree.branch p next) := by
  unfold Tree.branch
  split
  · exact h _
  · exact ⟨hp,h⟩

theorem bind_in {R : A → Prop} {R' : B → Prop} {t : Tree A} {f : A → Tree B}
    (ht : TreeIn P R t) (hf : ∀ a, R a → TreeIn P R' (f a)) : TreeIn P R' (t.bind f) := by
  induction t with
  | leaf a => exact hf a ht
  | ask p g ih => exact ⟨ht.1,fun s => ih s (ht.2 s)⟩

theorem lower_in {t : Term} (h : TermIn (deep 1 P) t) : TermIn P (Tree.lower t) := by
  induction t with
  | int => trivial
  | var d i j =>
    cases d with
    | zero => trivial
    | succ d => exact (deep_succ d i j).mp h
  | add _ _ ha hb => exact plus_in (ha h.1) (hb h.2)
  | mul _ _ ha hb => exact times_in (ha h.1) (hb h.2)

theorem drop_in {R : A → Prop} {t : Tree A} (h : TreeIn (deep 1 P) R t) :
    TreeIn P R (Tree.drop t) := by
  induction t with
  | leaf => exact h
  | ask p f ih => exact branch_in (lower_in h.1) fun s => ih s (h.2 s)

/-! Polynomials over terms. -/

theorem ListIn.nil : ListIn P [] := fun _ m => nomatch m

theorem ListIn.cons {t : Term} {l : List Term} (a : TermIn P t) (b : ListIn P l) :
    ListIn P (t::l) := by
  intro x m
  cases m with
  | head => exact a
  | tail _ m => exact b x m

theorem ListIn.head {t : Term} {l : List Term} (h : ListIn P (t::l)) : TermIn P t := h t (.head _)

theorem ListIn.tail {t : Term} {l : List Term} (h : ListIn P (t::l)) : ListIn P l :=
  fun x m => h x (.tail _ m)

theorem ListIn.reverse {l : List Term} (h : ListIn P l) : ListIn P l.reverse :=
  fun x m => h x (List.mem_reverse.mp m)

theorem ListIn.map_lower {l : List Term} (h : ListIn (deep 1 P) l) :
    ListIn P (l.map Tree.lower) := by
  intro x m
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp m
  exact lower_in (h y ym)

theorem add_in {p q : List Term} (hp : ListIn P p) (hq : ListIn P q) :
    ListIn P (Poly.add symbolic p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q => exact .cons (plus_in hp.head hq.head) (ih hp.tail hq.tail)

theorem scale_in {a : Term} {p : List Term} (ha : TermIn P a) (hp : ListIn P p) :
    ListIn P (Poly.scale symbolic a p) := by
  intro x m
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp m
  exact times_in ha (hp y ym)

theorem mul_in {p q : List Term} (hp : ListIn P p) (hq : ListIn P q) :
    ListIn P (Poly.mul symbolic p q) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    exact add_in (scale_in hp.head hq) (.cons trivial (ih hp.tail))

theorem diff_in {n : Nat} {p : List Term} (hp : ListIn P p) : ListIn P (Poly.diff symbolic n p) := by
  induction p generalizing n with
  | nil => exact .nil
  | cons a p ih => exact .cons (times_in trivial hp.head) (ih hp.tail)

theorem deriv_in {p : List Term} (hp : ListIn P p) : ListIn P (Poly.deriv symbolic p) := by
  apply diff_in
  cases p with
  | nil => exact .nil
  | cons a p => exact hp.tail

theorem collect_in (u : Cell) {a : Term} (h : TermIn P a) : ListIn P (Poly.collect u a) := by
  induction a with
  | int => exact .cons trivial .nil
  | var l i j =>
    unfold Poly.collect
    split
    · exact .cons trivial (.cons trivial .nil)
    · exact .cons h .nil
  | add _ _ ha hb => exact add_in (ha h.1) (hb h.2)
  | mul _ _ ha hb => exact mul_in (ha h.1) (hb h.2)

/-! Signed remainder sequences and Sturm–Tarski counts. -/

theorem cancel_in {a b : Term} {p q : List Term} (ha : TermIn P a) (hb : TermIn P b)
    (hp : ListIn P p) (hq : ListIn P q) : ListIn P (Euclid.cancel symbolic a b p q) := by
  induction q generalizing p with
  | nil => cases p <;> exact .nil
  | cons c q ih =>
    cases p with
    | nil => exact scale_in ha hq
    | cons d p =>
      exact .cons (plus_in (times_in ha hq.head) (times_in trivial (times_in hb hp.head)))
        (ih hp.tail hq.tail)

theorem step_in (fuel : Nat) {p q : List Term} (hp : ListIn P p) (hq : ListIn P q) :
    TreeIn P any (Euclid.step fuel p q) := by
  induction fuel generalizing p q with
  | zero => trivial
  | succ fuel ih =>
    match p, q, hp, hq with
    | [], _, _, _ => trivial
    | _::_, [], _, _ => trivial
    | a::p, b::q, hp, hq =>
      unfold Euclid.step
      refine branch_in hp.head fun s => ?_
      split
      · exact ih hp.tail hq
      refine branch_in hq.head fun t => ?_
      split
      · exact ih hp hq.tail
      split
      · exact bind_in (ih hp (cancel_in hp.head hq.head hp.tail hq.tail)) fun _ _ => trivial
      · exact bind_in (ih hq (cancel_in hq.head hp.head hq.tail hp.tail)) fun _ _ => trivial

theorem compute_in {p q : List Term} (hp : ListIn P p) (hq : ListIn P q) :
    TreeIn P any (Euclid.compute p q) := step_in _ hp.reverse hq.reverse

theorem expand_in {p q : List Term} {c : Tests Term} (hp : ListIn P p) (hq : ListIn P q)
    (hc : TestsIn P c) : TreeIn P any (Moments.expand p q c) := by
  induction c generalizing q with
  | nil => exact compute_in hp (mul_in (deriv_in hp) hq)
  | cons x c ih =>
    have hu : ListIn P x.1 := hc x (.head _)
    have hc' : TestsIn P c := fun y m => hc y (.tail _ m)
    have hv : ListIn P (Poly.mul symbolic q x.1) := mul_in hq hu
    refine bind_in (ih (mul_in hv hu) hc') fun _ _ => bind_in (ih ?_ hc') fun _ _ => trivial
    unfold Moments.second
    split
    · exact hq
    · exact hv

theorem positive_in {p : List Term} {c : Tests Term} (hp : ListIn P p) (hc : TestsIn P c) :
    TreeIn P any (Moments.positive p c) :=
  bind_in (expand_in hp (.cons trivial .nil) hc) fun _ _ => trivial

/-! Univariate sign conditions. -/

theorem see_in (left : Bool) {p : List Term} (hp : ListIn P p) : TreeIn P any (Line.see left p) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    refine branch_in hp.head fun s => ?_
    split
    · exact ih hp.tail
    · trivial

theorem TestsIn.tail {x : List Term × Sign} {c : Tests Term} (h : TestsIn P (x::c)) :
    TestsIn P c := fun y m => h y (.tail _ m)

theorem build_in {c : Tests Term} (hc : TestsIn P c) : TreeIn P (ListIn P) (Line.build c) := by
  induction c with
  | nil => exact ListIn.cons trivial .nil
  | cons x c ih =>
    refine bind_in (see_in false (hc x (.head _)).reverse) fun s _ => ?_
    split
    · exact ih hc.tail
    · exact bind_in (ih hc.tail) fun q hq => mul_in (hc x (.head _)) hq

theorem atEnd_in (left : Bool) {c : Tests Term} (hc : TestsIn P c) :
    TreeIn P any (Line.atEnd left c) := by
  induction c with
  | nil => trivial
  | cons x c ih =>
    refine bind_in (see_in left (hc x (.head _)).reverse) fun s _ => ?_
    split
    · exact ih hc.tail
    · trivial

theorem check_in {c : Tests Term} (hc : TestsIn P c) : TreeIn P any (Line.check c) := by
  unfold Line.check
  split
  · rename_i b a s
    have h := hc _ (.head _)
    exact branch_in h.tail.head fun _ => by
      split
      · exact branch_in h.head fun _ => trivial
      · trivial
  · unfold Line.general
    refine bind_in (atEnd_in false hc) fun _ _ => ?_
    split
    · trivial
    refine bind_in (atEnd_in true hc) fun _ _ => ?_
    split
    · trivial
    exact bind_in (build_in hc) fun p hp => positive_in (mul_in hp (deriv_in hp)) hc

/-! Projection of one coordinate and of a block. -/

theorem prune_in {R : A → Prop} (m : Tree.Known) {t : Tree A} (h : TreeIn P R t) :
    TreeIn P R (Tree.prune m t) := by
  induction t generalizing m with
  | leaf => exact h
  | ask p f ih =>
    unfold Tree.prune
    split
    · exact ih _ _ (h.2 _)
    · exact ⟨h.1,fun s => ih _ _ (h.2 s)⟩

theorem choose_in {f : Sign → Tree Bool} (h : ∀ s, TreeIn P any (f s)) :
    TreeIn P any (Tree.choose f) :=
  bind_in (h _) fun _ _ => by
    split
    · trivial
    exact bind_in (h _) fun _ _ => by
      split
      · trivial
      exact h _

theorem path_in (u : Cell) {c : Tests Term} {t : Tree Bool} (hc : TestsIn P c)
    (ht : TreeIn P any t) : TreeIn P any (path u c t) := by
  induction t generalizing c with
  | leaf b =>
    unfold path
    split
    · exact check_in hc
    · trivial
  | ask a next ih =>
    unfold path
    split
    · refine choose_in fun s => ih s ?_ (ht.2 s)
      intro x m
      cases m with
      | head => exact collect_in u ht.1
      | tail _ m => exact hc x m
    · exact branch_in ht.1 fun s => ih s hc (ht.2 s)

theorem project_in (u : Cell) {t : Tree Bool} (ht : TreeIn P any t) :
    TreeIn P any (Field.project u t) :=
  path_in u (fun _ m => nomatch m) (prune_in _ ht)

theorem projectList_in (l : List Cell) {t : Tree Bool} (ht : TreeIn P any t) :
    TreeIn P any (projectList l t) := by
  induction l with
  | nil => exact ht
  | cons u l ih => exact project_in u ih

theorem block_in (k d : Nat) {t : Tree Bool} (ht : TreeIn (deep 1 P) any t) :
    TreeIn P any (block k d t) := drop_in (projectList_in _ ht)

/-- Field elimination asks only polynomials in the free coordinates. -/
theorem compile_in {p : Sentence} (h : SentIn P p) : TreeIn P any (Field.compile p) := by
  induction p generalizing P with
  | truth => trivial
  | equal a b | less a b =>
    exact branch_in (R := any) (next := fun s => .leaf (decide (s = _)))
      (plus_in h.1 (times_in (a := .int (-1)) trivial h.2)) fun _ => trivial
  | neg _ ih => exact bind_in (ih h) fun _ _ => trivial
  | both _ _ ih jh =>
    exact bind_in (ih h.1) fun _ _ => by
      split
      · exact jh h.2
      · trivial
  | ex k d _ ih => exact block_in k d (ih h)

end EH26.Support75
