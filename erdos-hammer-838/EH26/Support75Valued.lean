module

public import EH26.Support75Field

/-! Mixed field and value-group elimination introduces no coordinate.
Cofinal substitution keeps only coefficients of the eliminated variable,
Fourier–Motzkin on the group moves linear forms, and labels drop terms. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Valued

variable {P Q : Rule} {A B : Type}

/-- Every asked polynomial and every group form is allowed, and every
leaf satisfies R. -/
def TestIn (P : Rule) (R : A → Prop) : Test A → Prop
  | .leaf a => R a
  | .ask a f => TermIn P a ∧ ∀ s, TestIn P R (f s)
  | .lt x y n => LinIn P x ∧ TestIn P R y ∧ TestIn P R n

theorem tbind_in {R : A → Prop} {R' : B → Prop} {t : Test A} {f : A → Test B}
    (ht : TestIn P R t) (hf : ∀ a, R a → TestIn P R' (f a)) : TestIn P R' (t.bind f) := by
  induction t with
  | leaf a => exact hf a ht
  | ask p g ih => exact ⟨ht.1,fun s => ih s (ht.2 s)⟩
  | lt x y n ih jh => exact ⟨ht.1,ih ht.2.1,jh ht.2.2⟩

theorem either_in {a b : Test Bool} (ha : TestIn P any a) (hb : TestIn P any b) :
    TestIn P any (Test.either a b) :=
  tbind_in ha fun z _ => by
    split
    · trivial
    · exact hb

theorem both_in {a b : Test Bool} (ha : TestIn P any a) (hb : TestIn P any b) :
    TestIn P any (Test.both a b) :=
  tbind_in ha fun z _ => by
    split
    · exact hb
    · trivial

theorem flip_in {a : Test Bool} (ha : TestIn P any a) : TestIn P any (Test.flip a) :=
  tbind_in ha fun _ _ => trivial

theorem ofTree_in {R : A → Prop} {t : Tree A} (h : TreeIn P R t) : TestIn P R (Test.ofTree t) := by
  induction t with
  | leaf => exact h
  | ask p f ih => exact ⟨h.1,fun s => ih s (h.2 s)⟩

theorem sub_in {x y : Lin} (hx : LinIn P x) (hy : LinIn P y) : LinIn P (x.sub y) := ⟨hx,hy⟩

theorem less_in {R : A → Prop} {x y : Lin} {a b : Test A} (hx : LinIn P x) (hy : LinIn P y)
    (ha : TestIn P R a) (hb : TestIn P R b) : TestIn P R (Test.less x y a b) :=
  ⟨sub_in hx hy,ha,hb⟩

theorem terms_in {l : Lin} (h : LinIn P l) : ListIn P l.terms := by
  induction l with
  | zero | var => exact .nil
  | val t => exact .cons h .nil
  | plus a b ha hb =>
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact ha h.1 x m
    · exact hb h.2 x m
  | scale _ a ih => exact ih h

theorem ListIn.append {l m : List Term} (hl : ListIn P l) (hm : ListIn P m) : ListIn P (l ++ m) := by
  intro x xm
  rcases List.mem_append.mp xm with xm | xm
  · exact hl x xm
  · exact hm x xm

theorem polys_in {R : A → Prop} {t : Test A} (h : TestIn P R t) : ListIn P t.polys := by
  induction t with
  | leaf => exact .nil
  | ask a f ih => exact .cons h.1 (((ih _ (h.2 _)).append (ih _ (h.2 _))).append (ih _ (h.2 _)))
  | lt a y n ih jh => exact ((terms_in h.1).append (ih h.2.1)).append (jh h.2.2)

/-! Leading terms and cofinal substitution. -/

abbrev LinOut (P : Rule) (r : Sign × Lin) : Prop := LinIn P r.2

theorem headStep_in {a : Term} {g : Lin} {tail : Sign × Lin} (ha : TermIn P a) (hg : LinIn P g)
    (ht : LinIn P tail.2) : TestIn P (LinOut P) (headStep a g tail) := by
  refine ⟨ha,fun s => ?_⟩
  by_cases hs : s = .zero <;> by_cases h0 : tail.1 = .zero <;>
    simp [hs,h0,TestIn,LinIn,LinOut,Test.less,Lin.sub,ha,hg,ht]

theorem lead_in {g : Lin} {l : List Term} (hg : LinIn P g) (hl : ListIn P l) :
    TestIn P (LinOut P) (lead g l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact tbind_in (ih hl.tail) fun r hr => headStep_in hl.head hg hr

theorem observe_in {g : Lin} {a : Term} (hg : LinIn P g) (ha : TermIn (deep 1 P) a) :
    TestIn P (LinOut P) (observe g a) :=
  lead_in hg (ListIn.map_lower (collect_in _ ha))

theorem rewriteLin_in {g l : Lin} (hg : LinIn P g) (hl : LinIn (deep 1 P) l) :
    TestIn P (LinIn P) (rewriteLin g l) := by
  induction l with
  | zero | var => trivial
  | val a => exact tbind_in (observe_in hg hl) fun r hr => hr
  | plus a b ha hb =>
    exact tbind_in (ha hl.1) fun x hx => tbind_in (hb hl.2) fun y hy => (show LinIn P (Lin.plus x y) from ⟨hx,hy⟩)
  | scale n a ih => exact tbind_in (ih hl) fun x hx => (hx : LinIn P (.scale n x))

theorem cofinal_in {R : A → Prop} {g : Lin} {t : Test A} (hg : LinIn P g)
    (ht : TestIn (deep 1 P) R t) : TestIn P R (cofinal g t) := by
  induction t with
  | leaf => exact ht
  | ask a f ih => exact tbind_in (observe_in hg ht.1) fun r _ => ih _ (ht.2 _)
  | lt l y n ih jh =>
    exact tbind_in (rewriteLin_in hg ht.1) fun x hx => ⟨hx,ih ht.2.1,jh ht.2.2⟩

/-! Boxes and the fiber recursion. -/

def Gap (P Q : Rule) (d : Nat) := ∀ k i j, P k i j → Q (if k < d then k else k+2) i j

theorem shift_in {d : Nat} (h : Gap P Q d) {t : Term} (ht : TermIn P t) :
    TermIn Q (Valued.shift d t) := by
  induction t with
  | int => trivial
  | var k i j => exact h k i j ht
  | add _ _ ha hb | mul _ _ ha hb => exact ⟨ha ht.1,hb ht.2⟩

theorem Gap.up {d : Nat} (h : Gap P Q d) : Gap (deep 1 P) (deep 1 Q) (d+1) := by
  intro k i j hk
  cases k with
  | zero =>
    rw [if_pos (by omega)]
    exact deep_low (by omega)
  | succ k =>
    have := h k i j ((deep_succ k i j).mp hk)
    by_cases lt : k < d
    · rw [if_pos (by omega : k+1 < d+1)]
      rw [if_pos lt] at this
      exact (deep_succ _ _ _).mpr this
    · rw [if_neg (by omega : ¬ k+1 < d+1)]
      rw [if_neg lt] at this
      exact (deep_succ (k+2) i j).mpr this

theorem insert_in {d : Nat} (h : Gap P Q d) {p : Sentence} (hp : SentIn P p) :
    SentIn Q (Valued.insert d p) := by
  induction p generalizing P Q d with
  | truth => trivial
  | equal | less => exact ⟨shift_in h hp.1,shift_in h hp.2⟩
  | neg _ ih => exact ih h hp
  | both _ _ ih jh => exact ⟨ih h hp.1,jh h hp.2⟩
  | ex _ _ _ ih => exact ih h.up hp

theorem gap_one : Gap (deep 1 P) (deep 3 P) 1 := by
  intro k i j hk
  cases k with
  | zero =>
    rw [if_pos (by omega)]
    exact deep_low (by omega)
  | succ k =>
    rw [if_neg (by omega),show k+1+2 = 3+k by omega]
    exact (deep_add 3 k i j).mpr ((deep_succ k i j).mp hk)

theorem box_in {a r s : Term} (ha : TermIn P a) (hr : TermIn P r) (hs : TermIn P s) :
    SentIn P (box a r s) :=
  ⟨⟨⟨hr,ha⟩,⟨hs,ha⟩,trivial⟩,⟨⟨hr,trivial,ha⟩,⟨hs,trivial,ha⟩,trivial⟩⟩

theorem addBox_in {p : Sentence} {t : Term} (hp : SentIn (deep 1 P) p)
    (ht : TermIn (deep 1 P) t) : SentIn (deep 1 (deep 2 P)) (addBox p t) := by
  rw [deep_deep]
  exact ⟨insert_in gap_one hp,box_in (shift_in gap_one ht) (deep_low (by omega))
    (deep_low (by omega))⟩

theorem fiber_in_len (n : Nat) : ∀ {P : Rule} (i : Nat) {p : Sentence} {ts : List Term},
    ts.length = n → SentIn (deep 1 P) p → ListIn (deep 1 P) ts → TestIn P any (fiber i p ts) := by
  induction n with
  | zero =>
    intro P i p ts len hp _
    rw [List.length_eq_zero_iff.mp len,fiber]
    exact ofTree_in (compile_in hp)
  | succ n ih =>
    intro P i p ts len hp hts
    match ts, len, hts with
    | t::ts, len, hts =>
      rw [fiber]
      refine either_in (both_in ⟨trivial,trivial,trivial,trivial,trivial⟩
        (ih (i+1) (by simpa using len) ⟨hp,hts.head,trivial⟩ hts.tail)) ?_
      refine cofinal_in trivial (cofinal_in trivial ?_)
      have h2 : deep 1 (deep 1 P) = deep 2 P := deep_deep 1 1
      rw [h2]
      refine ih (i+1) (by simpa using len) (addBox_in hp hts.head) ?_
      intro x m
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp m
      rw [deep_deep]
      exact shift_in gap_one (hts.tail y ym)

theorem fiber_in (i : Nat) {p : Sentence} {ts : List Term} (hp : SentIn (deep 1 P) p)
    (hts : ListIn (deep 1 P) ts) : TestIn P any (fiber i p ts) :=
  fiber_in_len _ i rfl hp hts

/-! Fourier–Motzkin on the value group. -/

def BoundsIn (P : Rule) (l : List Bound) : Prop := ∀ b ∈ l, LinIn P b.num

theorem splitLin_in {y : Lin} (h : LinIn P y) : LinIn P (splitLin y).2 := by
  induction y with
  | zero => trivial
  | var i => cases i <;> trivial
  | val => exact h
  | plus a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | scale n a ih => exact ih h

theorem all_test_in {X : Type} {l : List X} {f : X → Test Bool}
    (h : ∀ x ∈ l, TestIn P any (f x)) : TestIn P any (Bound.all l f) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact both_in (h x (.head _)) (ih fun y m => h y (.tail _ m))

theorem cmp_in {p q : Bound} (hp : LinIn P p.num) (hq : LinIn P q.num) :
    TestIn P any (Bound.cmp p q) := by
  unfold Bound.cmp
  split
  · exact less_in hp hq trivial trivial
  · exact less_in hq hp trivial trivial

theorem test_in {l r : List Bound} (hl : BoundsIn P l) (hr : BoundsIn P r) :
    TestIn P any (Bound.test l r) :=
  all_test_in fun p mp => all_test_in fun q mq => cmp_in (hl p mp) (hr q mq)

def ContIn (P : Rule) (c : Cont) : Prop :=
  ∀ l r, BoundsIn P l → BoundsIn P r → TestIn P any (c l r)

theorem BoundsIn.cons {b : Bound} {l : List Bound} (hb : LinIn P b.num) (hl : BoundsIn P l) :
    BoundsIn P (b::l) := by
  intro x m
  cases m with
  | head => exact hb
  | tail _ m => exact hl x m

theorem vbranch_in {l r : List Bound} {a b : Cont} (n : Int) {y : Lin} (hl : BoundsIn P l)
    (hr : BoundsIn P r) (ha : ContIn P a) (hb : ContIn P b) (hy : LinIn P y) :
    TestIn P any (Valued.branch l r a b n y) := by
  unfold Valued.branch
  split
  · exact ⟨hy,ha l r hl hr,hb l r hl hr⟩
  · exact either_in (ha _ _ hl (.cons hy hr)) (hb _ _ (.cons hy hl) hr)
  · exact either_in (ha _ _ (.cons hy hl) hr) (hb _ _ hl (.cons hy hr))

theorem vproject_in {t : Test Bool} (h : TestIn P any t) : ContIn P (Valued.project t) := by
  induction t with
  | leaf z =>
    intro l r hl hr
    unfold Valued.project
    split
    · exact test_in hl hr
    · trivial
  | ask a f ih => exact fun l r hl hr => ⟨h.1,fun s => ih s (h.2 s) l r hl hr⟩
  | lt y a b ih jh =>
    exact fun l r hl hr => vbranch_in _ hl hr (ih h.2.1) (jh h.2.2) (splitLin_in h.1)

theorem group_in {t : Test Bool} (h : TestIn P any t) : TestIn P any (group t) :=
  vproject_in h [] [] (fun _ m => nomatch m) (fun _ m => nomatch m)

theorem groups_in (n : Nat) {t : Test Bool} (h : TestIn P any t) : TestIn P any (groups n t) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact ih (group_in h)

/-! Field quantifiers of the mixed language. -/

theorem label_in (n i : Nat) (a : Lin) : LinIn P (a.label n i) := by
  induction a generalizing i with
  | zero | var | val => trivial
  | plus a b ha hb => exact ⟨ha _,hb _⟩
  | scale k a ih => exact ih _

theorem labels_in (n i : Nat) (l : Literals) : TestIn P any (labels n i l) := by
  induction l generalizing i with
  | nil => trivial
  | cons x l ih => exact both_in ⟨label_in _ _ _,trivial,trivial⟩ (ih _)

def LitsIn (P : Rule) (l : Literals) : Prop := ∀ x ∈ l, LinIn P x.1

theorem lits_terms_in {l : Literals} (h : LitsIn P l) : ListIn P (terms l) := by
  intro x m
  obtain ⟨y,ym,xm⟩ := List.mem_flatMap.mp m
  exact terms_in (h y ym) x xm

theorem solve_in {p : Sentence} {l : Literals} (hp : SentIn (deep 1 P) p)
    (hl : LitsIn (deep 1 P) l) : TestIn P any (solve p l) :=
  groups_in _ (both_in (fiber_in 0 hp (lits_terms_in hl)) (labels_in _ _ _))

theorem require_in {t : Term} (s : Sign) (ht : TermIn P t) : SentIn P (require t s) := by
  cases s
  · exact ⟨ht,trivial⟩
  · exact ⟨ht,trivial⟩
  · exact ⟨trivial,ht⟩

theorem LitsIn.cons {x : Lin × Bool} {l : Literals} (hx : LinIn P x.1) (hl : LitsIn P l) :
    LitsIn P (x::l) := by
  intro y m
  cases m with
  | head => exact hx
  | tail _ m => exact hl y m

theorem paths_in {t : Test Bool} {p : Sentence} {l : Literals} (ht : TestIn (deep 1 P) any t)
    (hp : SentIn (deep 1 P) p) (hl : LitsIn (deep 1 P) l) : TestIn P any (paths t p l) := by
  induction t generalizing p l with
  | leaf b =>
    unfold paths
    split
    · exact solve_in hp hl
    · trivial
  | ask a f ih =>
    exact either_in (ih _ (ht.2 _) ⟨hp,require_in _ ht.1⟩ hl)
      (either_in (ih _ (ht.2 _) ⟨hp,require_in _ ht.1⟩ hl)
        (ih _ (ht.2 _) ⟨hp,require_in _ ht.1⟩ hl))
  | lt a y n ih jh =>
    exact either_in (ih ht.2.1 hp (.cons ht.1 hl)) (jh ht.2.2 hp (.cons ht.1 hl))

theorem field_in {t : Test Bool} (h : TestIn (deep 1 P) any t) : TestIn P any (field t) :=
  paths_in h trivial (fun _ m => nomatch m)

/-- Mixed elimination keeps every asked polynomial and group form in the
free coordinates of the formula. -/
theorem reduce_in {p : Formula} (h : FormIn P p) : TestIn P any p.reduce := by
  induction p generalizing P with
  | pure p => exact ofTree_in (compile_in h)
  | cmp a b => exact less_in h.1 h.2 trivial trivial
  | neg _ ih => exact flip_in (ih h)
  | both _ _ ih jh => exact both_in (ih h.1) (jh h.2)
  | exF _ ih => exact field_in (ih h)
  | exG _ ih => exact group_in (ih h)

theorem observations_in {p : Formula} (h : FormIn P p) : ListIn P p.observations :=
  polys_in (reduce_in h)

end EH26.Support75
