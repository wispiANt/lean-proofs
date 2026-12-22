module

public import EH26.Goal83

/-! Word programs and dominance tests pass from the actual reports to the
formal slate of every word. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Chart83
open Std Lean.Grind Linear Trajectory Describe60 Free80 Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Truth67 (Expr Menu)
open Order69 (Label)
open Natural (Group)

/-- The word condition of a private sweep consults finitely many rows. -/
theorem plan_local {B : Type} (p : Word53.Source B) (r : Report B) :
    Finite75.Local fun lin => Word53.word p (Finite75.with' r lin) := by
  apply (Finite75.Local.all (List.finRange r.colors.length) fun i _ =>
    Finite75.holds (Word53.lower p) r (fun g is => g (is.map r.colors.get)) (p.compile ())
      fun _ => i).congr
  intro lin
  exact ⟨fun h i => h i (Word53.listed i),fun h i _ => h i⟩

variable {F B C J : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [DecidableEq B] [DecidableEq C] {a : Nat}
  {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d} {x : Matrix R k d}
  {h : R.Enum.Independent x l} {c : Index → C} {S : J → Side (Group F)} {m : J → Menu C a}

theorem ordered_range (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  rw [List.getElem_finRange,List.getElem_finRange]
  exact lt

/-- The colors of a selection, read down to the records of the stage. -/
theorem sel_colors {up : B → C} {down : C → B} (left : ∀ b, down (up b) = b) {N : Nat}
    {cs : Fin N → B} (g : Sel c (up ∘ cs)) (i : Fin N) : down (c (g.1 i)) = cs i :=
  (congrArg down (congrFun g.2.2 i)).trans (left _)

/-- The entries of the selected sites are linked, in the order of the word. -/
theorem site_links {up : B → C} {u : Menu B a} {A : Entries (Group F)}
    (cols : Columns o l x h c S m up u A) {N : Nat} (cs : Fin N → B) (is : List (Fin N)) :
    Links (Fv o l x h m (up ∘ cs)) (Av c S (up ∘ cs))
      (is.flatMap fun i => (Truth67.slots u (some (cs i))).map (Truth70.eval o l x h N [i.val]))
      fun g => is.flatMap fun i => A.site (g.1 i) :=
  Links.flatMap is _ _ fun i _ => cols.site N cs i

/-- The marks of the formal slate are linked to the marks of the tape. -/
theorem slate_marks {up : B → C} {u : Menu B a} {T : Tests} {τ : Index → Tape F}
    (obs : Observes o l x h c S m up u T τ) (cs : List B) :
    MarkList (Fv o l x h m (up ∘ cs.get)) (Av c S (up ∘ cs.get))
      (Truth70.slate o l x h u cs T).tests
      fun g => (parts ((List.finRange cs.length).map g.1)).flatMap (actual T τ) := by
  refine (MarkList.map (Word53.labels T cs.length) (Truth70.mark o l x h u cs)
    (fun p (g : Sel c (up ∘ cs.get)) => markOf τ (p.1.map g.1) p.2) fun p hp => ?_).congr fun g => ?_
  · obtain ⟨is,his,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨mem,len⟩ := List.mem_filter.mp hq
    have inc : is.Pairwise (· < ·) := List.Pairwise.sublist (parts_mem.mp his) (ordered_range _)
    have key := obs cs.length cs.get is inc q.2 (by rw [← beq_iff_eq.mp len]; exact mem)
    have e : (is.filterMap fun i => cs[i.val]?) = is.map cs.get := by
      rw [← List.filterMap_eq_map]
      congr 1
      funext i
      simp
    unfold Truth70.mark
    rw [e]
    exact key
  · simp only [parts_map,List.flatMap_map,Word53.labels,List.map_flatMap,List.map_map,
      Function.comp_def,actual_marks,List.length_map]

/-- The linear lists of a formal slate and of the selected reports. -/
theorem slate_links {up : B → C} {u : Menu B a} {A : Entries (Group F)} {T : Tests}
    {τ : Index → Tape F} (cols : Columns o l x h c S m up u A)
    (obs : Observes o l x h c S m up u T τ) (cs : List B) :
    Links (Fv o l x h m (up ∘ cs.get)) (Av c S (up ∘ cs.get))
      (nonzero (Truth70.slate o l x h u cs T).tests ++ (Truth70.slate o l x h u cs T).common ++
        (List.finRange cs.length).flatMap fun i =>
          (Truth67.slots u (some (cs.get i))).map (Truth70.eval o l x h cs.length [i.val]))
      fun g => nonzero ((parts ((List.finRange cs.length).map g.1)).flatMap (actual T τ)) ++
        A.common ++ (List.finRange cs.length).flatMap fun i => A.site (g.1 i) :=
  ((slate_marks obs cs).nonzero.append (cols.common _ cs.get)).append (site_links cols cs.get _)

theorem zip_list {X Y : Type} (cs : List X) (f : X × Nat → Y) :
    cs.zipIdx.map f = (List.finRange cs.length).map fun i => f (cs.get i,i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The report of the formal slate has the fields of the selected report. -/
theorem slate_report {up : B → C} {down : C → B} (left : ∀ b, down (up b) = b) {u : Menu B a}
    {A : Entries (Group F)} {T : Tests} {τ : Index → Tape F}
    (cols : Columns o l x h c S m up u A) (obs : Observes o l x h c S m up u T τ) (cs : List B)
    (g : Sel c (up ∘ cs.get)) :
    (selected T (down ∘ c) τ A ((List.finRange cs.length).map g.1)).report =
      Finite75.with' (Truth70.slate o l x h u cs T).report
        (cone (nonzero ((parts ((List.finRange cs.length).map g.1)).flatMap (actual T τ)) ++
          A.common ++ (List.finRange cs.length).flatMap fun i => A.site (g.1 i))) := by
  have co : (selected T (down ∘ c) τ A ((List.finRange cs.length).map g.1)).report.colors =
      (Truth70.slate o l x h u cs T).report.colors := by
    rw [Truth70.colors]
    apply List.ext_getElem
    · simp [Cert50.selected,Slate.report]
    · intro i hi hj
      have := sel_colors left g ⟨i,hj⟩
      simpa [Cert50.selected,Slate.report] using this
  have si : (selected T (down ∘ c) τ A ((List.finRange cs.length).map g.1)).report.signs =
      (Truth70.slate o l x h u cs T).report.signs := (slate_marks obs cs).signs g
  have sz : (selected T (down ∘ c) τ A ((List.finRange cs.length).map g.1)).report.sizes =
      (Truth70.slate o l x h u cs T).report.sizes := by
    change A.common.length :: _ = (Truth70.slate o l x h u cs T).common.length :: _
    congr 1
    · exact (cols.common _ cs.get).length g
    · change _ = (cs.zipIdx.map _).map _
      rw [zip_list]
      simp only [Cert50.selected,List.map_map]
      exact List.map_congr_left fun i _ => (cols.site _ cs.get i).length g
  have li : (selected T (down ∘ c) τ A ((List.finRange cs.length).map g.1)).report.linear =
      cone (nonzero ((parts ((List.finRange cs.length).map g.1)).flatMap (actual T τ)) ++
          A.common ++ (List.finRange cs.length).flatMap fun i => A.site (g.1 i)) := by
    simp only [Slate.report,Cert50.selected,List.map_map,List.flatMap_map]
    rfl
  rw [← li]
  unfold Finite75.with'
  rw [← co,← si,← sz]

theorem slate_linear (u : Menu B a) (T : Tests) (cs : List B) :
    (Truth70.slate o l x h u cs T).report.linear =
      cone (nonzero (Truth70.slate o l x h u cs T).tests ++ (Truth70.slate o l x h u cs T).common ++
        (List.finRange cs.length).flatMap fun i =>
          (Truth67.slots u (some (cs.get i))).map (Truth70.eval o l x h cs.length [i.val])) := by
  change cone (_ ++ (cs.zipIdx.map _).flatMap Prod.snd) = _
  rw [zip_list,List.flatMap_map]

/-- **Words.** -/
theorem words (signs : MixedSigns o l x h c S m) {up : B → C} {down : C → B}
    (left : ∀ b, down (up b) = b) {u : Menu B a} {A : Entries (Group F)} {T : Tests}
    {τ : Index → Tape F} (cols : Columns o l x h c S m up u A) (obs : Observes o l x h c S m up u T τ)
    {P : Report B → Prop} (loc : ∀ r, Finite75.Local fun lin => P (Finite75.with' r lin))
    (act : Checked T (down ∘ c) τ A P) (cs : List B) :
    P (Truth70.slate o l x h u cs T).report := by
  have key := local_of signs (slate_links cols obs cs) (loc (Truth70.slate o l x h u cs T).report)
    fun g => by
      rw [← slate_report left cols obs cs g]
      exact act _ (Array74.line g.2.1)
  rw [← slate_linear] at key
  exact key

/-- **Winners.** No observation is read. -/
theorem winners (valid : Truth70.Valid o) (signs : MixedSigns o l x h c S m) {up : B → C}
    {down : C → B} (left : ∀ b, down (up b) = b) {u : Menu B a} {A : Entries (Group F)}
    (cols : Columns o l x h c S m up u A) {X : Type} (D : Syntax60.Cert X B) {T : Tests}
    {τ : Index → Tape F} (act : Checked T (down ∘ c) τ A fun r => D.check r) :
    Race71.Tested o l x u D := by
  refine Race76.transfer (G:=Group F) o valid l x h u D
    (fun cs s => ∃ xs, Increasing xs ∧ xs.map (down ∘ c) = cs ∧ s = selected T (down ∘ c) τ A xs)
    ?_ ?_ ?_
  · intro n cs tests
    have lk : Links (Fv o l x h m (up ∘ cs)) (Av c S (up ∘ cs))
        (Race76.coords o l x h u cs (List.finRange n))
        fun g => A.common ++ (List.finRange n).flatMap fun i => A.site (g.1 i) := by
      simp only [Race76.coords,Race71.view,List.flatMap_map]
      exact (cols.common n cs).append (site_links cols cs _)
    obtain ⟨g,ok⟩ := agree signs (tests.map fun p => (dot p (Race76.coords o l x h u cs (List.finRange n)),
        fun g => dot p (A.common ++ (List.finRange n).flatMap fun i => A.site (g.1 i)))) (by
      intro t ht
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
      exact lk.dot p)
    refine ⟨_,⟨(List.finRange n).map g.1,Array74.line g.2.1,?_,rfl⟩,fun p hp neg => ?_⟩
    · apply List.ext_getElem
      · simp
      · intro i hi hj
        have := sel_colors left g ⟨i,by simpa using hj⟩
        simpa using this
    · refine (Linked75.negative (ok _ (List.mem_map_of_mem hp))).mpr ?_
      simpa only [Cert50.selected,List.flatMap_map] using neg
  · rintro cs s ⟨xs,_,rfl,rfl⟩
    simp [Cert50.selected,Slate.report,Function.comp_def]
  · rintro cs s ⟨xs,inc,_,rfl⟩
    exact act xs inc

end EH26.Frame.Chart83
