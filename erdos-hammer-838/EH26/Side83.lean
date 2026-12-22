module

public import EH26.Goal83

/-! The two sides of every pivot comparison of a stored stage. Each formal
side is linked, block by block, to the stored entries which `Cells83` lists.
The two sides have different colors at the pivot, so each is read at its own
selection. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Chart83
open Std Lean.Grind Linear Trajectory Describe60 Free80 Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Truth67 (Expr Menu)
open Order69 (Label)
open Natural (Group)
open Erdos838.Group (Word)
open Plan81 (glob loc)
variable {F A B C J : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat}
  {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d} {x : Matrix R k d}
  {h : R.Enum.Independent x l} {c : Index → C} {S : J → Side (Group F)} {m : J → Menu C a}

/-- A selection read at every natural number. -/
def extend {N : Nat} (g : Fin N → Index) (i : Nat) : Index := if hi : i < N then g ⟨i,hi⟩ else ⟨[]⟩

theorem extend_at {N : Nat} (g : Fin N → Index) {i : Nat} (hi : i < N) : extend g i = g ⟨i,hi⟩ :=
  dif_pos hi

theorem extend_range {N : Nat} (g : Fin N → Index) :
    (List.range N).map (extend g) = (List.finRange N).map g := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
    exact extend_at g (by simpa using hi)

/-- The tests of a word as single marks, one for each label. -/
theorem actual_labels (T : Tests) (τ : Index → Tape F) {N : Nat} (g : Fin N → Index) :
    (parts ((List.finRange N).map g)).flatMap (actual T τ) =
      (Word53.labels T N).map fun p => markOf τ (p.1.map g) p.2 := by
  rw [parts_map,List.flatMap_map,Word53.labels,List.map_flatMap]
  apply congrArg (fun f => (parts (List.finRange N)).flatMap f)
  funext is
  rw [actual_marks,List.map_map,List.length_map]
  rfl

/-- The marks of a physical word are the actual marks. -/
theorem marks_links {up : B → C} {u : Menu B a} {T : Tests} {τ : Index → Tape F}
    (obs : Observes o l x h c S m up u T τ) (back : Bool) {N : Nat} (f : Nat → B) :
    let ρ := fun i : Fin N => f (Pass62.pos back N i.val)
    MarkList (Fv o l x h m (up ∘ ρ)) (Av c S (up ∘ ρ)) (Order71.marks o l x h u T back N f)
      fun g => (parts ((List.range N).map (extend g.1))).flatMap (actual T τ) := by
  intro ρ
  have k := MarkList.map (V:=Fv o l x h m (up ∘ ρ)) (W:=Av c S (up ∘ ρ)) (Word53.labels T N)
    (Truth70.mark o l x h u (Report68.physical back N f))
    (fun p g => markOf τ (p.1.map g.1) p.2) (by
      intro p hp
      obtain ⟨is,mem,hq'⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hq'
      obtain ⟨hT,he⟩ := List.mem_filter.mp hq
      have inc : is.Pairwise (· < ·) :=
        List.Pairwise.sublist (parts_mem.mp mem) (List.pairwise_iff_getElem.mpr
          fun i j hi hj ij => by simpa using ij)
      have word : (is.filterMap fun i => (Report68.physical back N f)[i.val]?) = is.map ρ := by
        have e : (fun i : Fin N => (Report68.physical back N f)[i.val]?) = some ∘ ρ := by
          funext i
          simp [Report68.physical,ρ]
        rw [e,List.filterMap_eq_map]
      have k := obs N ρ is inc q.2 (by rw [← eq_of_beq he]; exact hT)
      simp only [Truth70.mark,word,Report68.length]
      exact k)
  exact k.congr fun g => by rw [extend_range,actual_labels]

/-- Consecutive entries of the part j at one position. -/
theorem cells_links (j : J) (len : (m j).common.length = (S j).common.length) {N : Nat}
    (ρ : Fin N → C) (E : Index → List (Group F)) (hs : (S j).site = E) {i : Nat} (hi : i < N) {b : C}
    (hb : ρ ⟨i,hi⟩ = b) (st n : Nat) :
    Links (Fv o l x h m ρ) (Av c S ρ)
      ((List.range n).map fun r => Truth70.eval o l x h N [i] (loc (m j) b (st+r)))
      fun g => Pivot83.cells (E (extend g.1 i)) st n := by
  subst hb hs
  refine (Links.map _ _ _ fun r _ => loc_link j len ρ ⟨i,hi⟩ (st+r)).congr fun g => ?_
  rw [extend_at _ hi]
  rfl

omit [DecidableEq A] in
theorem start_eq (D : Syntax60.Cert A B) (b d : B) :
    Menu76.start D.layout.dim D.l.new D.recipe.oldLocal D.size b d = Pivot83.start D b d := by
  unfold Menu76.start Pivot83.start Syntax60.Cert.widths Table66.prefixOf
  congr 4
  exact congrArg (fun q : DecidableEq B => @List.idxOf B (@instBEqOfDecidableEq B q) d D.l.new) (Subsingleton.elim _ _)

/-- **One side.** It is linked to the stored entries in the order of `acts`. -/
theorem side_links {up : B → C} {D : Syntax60.Cert A B} {E : Entries (Group F)}
    {τ : Index → Tape F} (j : J) (hc : (S j).common = E.common) (hs : (S j).site = E.site)
    (len : (m j).common.length = (S j).common.length)
    {u : Menu B a} (obs : Observes o l x h c S m up u D.tests τ)
    {n : Nat} (decode : Fin n → B) (w : Word n) (s : Bool) :
    let ρ := fun i : Fin w.n => Entries75.tint D.l.back decode w s i.val
    Links (Fv o l x h m (up ∘ ρ)) (Av c S (up ∘ ρ))
      (Exact75.side o l x h u D.tests D.l.back decode
        (Menu76.rows decode D.layout.dim D.l.new D.recipe.oldCommon D.recipe.oldLocal D.size
          (glob (m j)) fun b => loc (m j) (up b)) w s)
      fun g => Pivot83.acts D E τ decode w s (extend g.1) := by
  intro ρ
  have at' {q : Nat} (hq : q < w.n) : (up ∘ ρ) ⟨Pass62.pos D.l.back w.n q,Pivot83.pos_lt _ hq⟩ =
      up (decode (Symbols61.colors w s q)) := by
    change up (decode (Symbols61.colors w s (Pass62.pos D.l.back w.n (Pass62.pos D.l.back w.n q)))) = _
    rw [Pass62.inv _ hq]
  have near (q : Nat) (hq : q < w.p) : Symbols61.colors w s q = w.color q := by
    cases s <;> simp [Symbols61.colors,Erdos838.Sweep.pivot,Nat.ne_of_lt hq]
  have piece {q : Nat} (hq : q < w.n) (b : B) (hb : decode (Symbols61.colors w s q) = b) (st k : Nat) :=
    cells_links (o:=o) (l:=l) (x:=x) (h:=h) (c:=c) j len (up ∘ ρ) E.site hs (Pivot83.pos_lt D.l.back hq)
      ((at' hq).trans (congrArg up hb)) st k
  unfold Exact75.side Pivot83.acts
  refine (marks_links obs D.l.back (decode ∘ Symbols61.colors w s)).nonzero.append
    (.append ?_ (.append ?_ ?_))
  · cases s
    · simp only [Bool.false_eq_true,if_false,Menu76.rows,List.map_map,start_eq]
      exact piece w.hp _ rfl _ _
    · simp only [if_true,Menu76.rows,List.map_map]
      exact piece w.hp (decode w.alt) (by simp [Symbols61.colors,Erdos838.Sweep.pivot]) _ _
  · refine Links.flatMap _ _ (fun i (g : Sel c (up ∘ ρ)) => Pivot83.cells (E.site (extend g.1 (Pass62.pos D.l.back w.n i)))
      D.recipe.oldLocal (D.layout.dim (decode (w.color i)))) fun i hi => ?_
    have lt : i < w.p := List.mem_range.mp (List.mem_reverse.mp hi)
    simp only [Menu76.rows,List.map_map]
    exact piece (Nat.lt_trans lt w.hp) _ (congrArg decode (near i lt)) _ _
  · cases s
    · simp only [Bool.false_eq_true,if_false,Menu76.rows,List.map_map,start_eq,← Nat.add_assoc]
      exact piece w.hp _ rfl _ _
    · simp only [if_true,Menu76.rows,List.map_map]
      refine (Links.map _ _ _ fun r _ => glob_link j len (up ∘ ρ) (D.recipe.oldCommon + r)).congr
        fun g => ?_
      rw [hc]
      rfl

/-- **Pivots.** The stage stores the entries E of the part j, cut by the
layout of D, and its observations are the marks of D.tests on τ. -/
theorem side_cones (signs : MixedSigns o l x h c S m) {up : B → C} {down : C → B}
    (left : ∀ b, down (up b) = b) {D : Syntax60.Cert A B} {E : Entries (Group F)}
    {τ : Index → Tape F} (common : E.common.length = D.recipe.oldCommon + D.size)
    (width : ∀ i, (E.site i).length = Fill62.block D)
    (rule : Pivot83.Ruled D (down ∘ c) τ E) (j : J) (hc : (S j).common = E.common)
    (hs : (S j).site = E.site) (len : (m j).common.length = (S j).common.length)
    {u : Menu B a} (obs : Observes o l x h c S m up u D.tests τ)
    {n : Nat} (decode : Fin n → B) (w : Word n)
    (leg : Pivot67.compatible D.l decode (w.color w.p) w.alt = true) :
    let rows := Menu76.rows decode D.layout.dim D.l.new D.recipe.oldCommon D.recipe.oldLocal D.size
      (glob (m j)) fun b => loc (m j) (up b)
    cone (Exact75.side o l x h u D.tests D.l.back decode rows w false) =
      cone (Exact75.side o l x h u D.tests D.l.back decode rows w true) := by
  let ρ := fun (s : Bool) (i : Fin w.n) => Entries75.tint D.l.back decode w s i.val
  have sh (s : Bool) (g : Sel c (up ∘ ρ s)) :
      Side75.Shown (down ∘ c) w.n (Entries75.tint D.l.back decode w s) (extend g.1) := by
    refine ⟨fun i j ij hj => ?_,fun i hi => ?_⟩
    · rw [extend_at _ (Nat.lt_trans ij hj),extend_at _ hj]
      exact g.2.1 _ _ ij
    · rw [extend_at _ hi]
      have := congrFun g.2.2 ⟨i,hi⟩
      simp only [Function.comp_apply] at this ⊢
      rw [this,left]
  intro rows
  exact cones signs
    (side_links (E:=E) (τ:=τ) j hc hs len obs decode w false)
    (side_links (E:=E) (τ:=τ) j hc hs len obs decode w true)
    fun f g => (Pivot83.change_cells common width rule w leg (sh false f) (sh true g)).2

end EH26.Frame.Chart83
