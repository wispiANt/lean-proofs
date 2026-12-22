module

public import EH26.Support75Parts

/-! The program of `Table66.compile` reads only the cells read by its
certificate: answer sentences, terms, reference columns, the shared
prefix and the earlier tape. With `Support75.lowered_in` its tests are
then supported on any tape containing those cells. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Valued EH26.Valued.Indexed EH26.Trajectory EH26.Frame

variable {A B : Type} (C : Syntax60.Cert A B) (T : Nat → Nat → Prop)

/-- Cells read by a certificate, below the binders each part lives under. -/
structure Reads (w : Nat) : Prop where
  matrix : ∀ i, SentIn (deep (C.d+1) (Cells T)) (C.matrix i)
  basis : ∀ i, SentIn (deep 1 (Cells T)) (C.basis i)
  region : ∀ b, SentIn (deep C.d (Cells T)) (C.region b)
  terms : ∀ t ∈ C.terms, TermIn (deep (C.d+C.m+C.k) (Cells T)) t
  ref : ∀ b sh i, T 0 (C.ref b sh i)
  shared : ∀ j < w, T 0 j
  tape : ∀ a b, (a,b) ∈ Place49.cells C.s → T (a+1) b

variable {C T} {w : Nat}
local notation "P0" => Cells T

/-! Depth bookkeeping. -/

theorem deep3 (a b c : Nat) (P : Rule) : deep c (deep b (deep a P)) = deep (a+b+c) P := by
  rw [deep_deep,deep_deep,Nat.add_assoc]

theorem Map.into {P : Rule} {a b : Nat} {f : Env Term} (m : Map P (deep a (deep b P0)) f) :
    Map P (deep (b+a) P0) f := by rwa [deep_deep] at m

theorem Map.castD {a a' b b' : Nat} {f : Env Term} (ha : a = a') (hb : b = b')
    (m : Map (deep a P0) (deep b P0) f) : Map (deep a' P0) (deep b' P0) f := ha ▸ hb ▸ m

theorem skipD (a n : Nat) : Map (deep a P0) (deep (a+n) P0) (Initial54.skipN n) :=
  (Map.skip (P := deep a P0) n).into

theorem raiseD {a b : Nat} {f : Env Term} (m : Map (deep a P0) (deep b P0) f) (n : Nat) :
    Map (deep (a+n) P0) (deep (b+n) P0) (Cell48.raise f n) := by
  have r := m.raise n
  rwa [deep_deep,deep_deep] at r

theorem joinD {a b c : Nat} {f g : Env Term} (mg : Map (deep b P0) (deep c P0) g)
    (mf : Map (deep a P0) (deep b P0) f) : Map (deep a P0) (deep c P0) (Move55.join g f) :=
  Map.join mg mf

theorem compareTest_in {n m N : Nat} {P : Rule} (L : Seed48.Layout B n m) (b : B) (d : Nat)
    (hN : m + d + m ≤ N) : SentIn (deep N P) (Matrix54Span.compareTest L b d) := by
  apply allBlock_in
  have fx (t : Fin m → Term) (ht : ∀ j, TermIn (deep n (deep N P)) (t j)) :
      SentIn (deep n (deep N P)) (Matrix54Span.fixes L b t) :=
    every_in _ _ fun i => ⟨dot_in _ _ (fun _ => ht _)
      (fun _ => dot_in _ _ (fun _ => ht _) (fun _ => slot_in _ (by omega))),slot_in _ (by omega)⟩
  have a := fx (fun j => .var (n+j.val) 0 0) fun j => by
    show deep n (deep N P) _ 0 0
    rw [deep_deep]
    exact deep_low (by omega)
  have c := fx (fun j => .var (n+(m+(d+j.val))) 0 0) fun j => by
    show deep n (deep N P) _ 0 0
    rw [deep_deep]
    exact deep_low (by omega)
  exact ⟨⟨a,c⟩,⟨c,a⟩⟩

theorem deepZero {p : Sentence} (hp : SentIn P0 p) : SentIn (deep 0 P0) p := by
  rwa [deep_zero]

variable (h : Reads C T w)
include h

/-! Certificate terms and sentences. -/

theorem graph_in : SentIn (deep (C.d+C.m) P0) (Start61.graph C) := by
  apply every_in
  intro i
  have q := SentIn.subst (skipD C.d C.m).lift (show SentIn (deep 1 (deep C.d P0)) (C.matrix i) by
    rw [deep_deep]
    exact h.matrix i)
  refine ⟨⟨deep_low (by omega),?_⟩,q⟩
  show deep 1 (deep (C.d+C.m) P0) (i.val+1) 0 0
  rw [deep_deep]
  exact deep_low (by omega)

theorem referenceTerm_in (b : B) (j : Fin C.n) :
    TermIn (deep (C.d+C.m) P0) (Start61.referenceTerm C b j) := by
  apply subst_all
  intro d' _ k le
  show T _ _
  rw [show C.m+C.d-(C.d+C.m) = 0 by omega]
  exact h.ref _ _ _

theorem factorTerm_in (b : B) (r : Fin (C.layout.dim b)) :
    TermIn (deep (C.d+C.m) P0) (Start61.factorTerm C b r) :=
  dot_in _ _ (fun _ => slot_in _ (by omega)) (fun j => referenceTerm_in h b j)

theorem coeff_in (p : Env (Coeff50.Entry C.layout) × Term) :
    TermIn (deep (C.d+C.m) P0) (Start61.coeff C p) := by
  unfold Start61.coeff
  refine subst_all (fun d i j => ?_) p.2
  unfold Start61.entryTerm
  exact ⟨slot_in _ (by omega),factorTerm_in h _ _⟩

theorem body_in : SentIn (deep (C.d+C.m) P0) (Start61.body C) :=
  ⟨graph_in h,all_in _ _ fun b _ => ⟨invTest_in _ _ (by omega),
    every_in _ _ fun j => ⟨trivial,factorTerm_in h b j⟩⟩,
    all_in _ _ fun p _ => signed_in _ (coeff_in h p)⟩

theorem site_in : SentIn P0 (Start61.site C) :=
  all_in _ _ fun init _ => allBlock_in C.d ⟨h.region init,someTuple_in C.m (by
    rw [deep_deep]
    exact body_in h)⟩

theorem blockTest_in : SentIn (deep C.m P0) (Start61.blockTest C) := by
  apply all_in
  intro init _
  apply allBlock_in C.d
  rw [deep_deep]
  refine ⟨SentIn.subst (raiseD (skipD 0 C.m) C.d |>.castD (by omega) (by omega)) (h.region init),?_⟩
  apply someTuple_in C.m
  rw [deep_deep]
  have g : Map (deep (C.d+C.m) P0) (deep (C.m+C.d+C.m) P0)
      (Cell48.raise (Cell48.raise (Initial54.skipN C.m) C.d) C.m) :=
    raiseD (raiseD (skipD 0 C.m) C.d) C.m |>.castD (by omega) (by omega)
  exact ⟨SentIn.subst g (graph_in h),all_in _ _ fun b _ => compareTest_in _ _ _ (by omega)⟩

/-! The common part, `Start61.joint`. -/

theorem localSpec_in : SentIn P0 (Start61.specs C w).localTest := by
  refine ⟨sweepNames_in fun p m => ?_,all_in _ _ fun b _ => ⟨shape_in C.d (h.region b),
    allBlock_in C.d ⟨h.region b,sweepNames_in fun p m => ?_⟩⟩⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact h.basis i
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [deep_deep]
    exact h.matrix i

theorem specs_in : SrcIn P0 ⟨0,0⟩ (Sweep53.Specs.source (B := B) (Start61.specs C w)) := by
  refine ⟨?_,deepZero (localSpec_in h),fields_in _ ?_⟩
  · show SentIn (deep 0 P0) _
    apply all_in
    intro k m
    exact ⟨fun _ => h.shared k (List.mem_range.mp m),fun _ => h.shared k (List.mem_range.mp m)⟩
  · exact SentIn.cast (by show C.d = 0 + C.d; omega)
      (⟨h.region true,h.region false⟩ : SentIn (deep C.d P0) (.both (C.region true) (C.region false)))

theorem graphFor_in (init : Bool) :
    SentIn (deep (C.d+C.m+C.k) P0) (Start61.graphFor C init) := by
  refine ⟨SentIn.subst ((skipD C.d (C.k+C.m)).castD rfl (by omega)) (h.region init),
    SentIn.subst (skipD (C.d+C.m) C.k) (graph_in h),every_in _ _ fun i => ?_⟩
  refine SentIn.subst ?_ (h.basis i)
  intro d' a j hd
  cases d' with
  | zero =>
    show TermIn _ (if a = 0 ∧ j = 0 then .var i.val 0 0 else .int 0)
    by_cases hc : a = 0 ∧ j = 0
    · rw [if_pos hc]
      show deep _ P0 _ 0 0
      exact deep_low (by have := i.isLt; omega)
    · rw [if_neg hc]
      trivial
  | succ d' =>
    intro le
    show T _ _
    rw [show C.k+(C.m+C.d)+d'-(C.d+C.m+C.k) = d' by omega]
    exact hd (by omega)

theorem startTerms_in : ∀ t ∈ Start61.terms C, TermIn (deep (C.d+C.m+C.k) P0) t := by
  intro t m
  rcases List.mem_append.mp m with m | m
  · exact h.terms t m
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    exact TermIn.subst (skipD (C.d+C.m) C.k) (coeff_in h p)

theorem startSource_in (n : Nat) : SrcIn P0 ⟨0,0⟩ (Start61.source C n) :=
  fields_in _ (fields_in _ (fields_in _
    (FormIn.cast (by show _ = 0 + C.d + C.m + C.k; omega)
      (⟨graphFor_in h true,matchQ_in n (startTerms_in h)⟩ :
      FormIn (deep (C.d+C.m+C.k) P0) (Start61.localTest C n)))))

theorem joint_in (n : Nat) : SrcIn P0 ⟨0,0⟩ (Start61.joint C w n) :=
  ⟨specs_in h,deepZero (site_in h),
    fields_in _ (SentIn.cast (by show _ = 0 + C.m; omega) (blockTest_in h)),startSource_in h n⟩

/-! The response part. -/

theorem refTerm_in (b : B) (j : Fin C.n) : TermIn P0 (Response62.refTerm C b j) := by
  unfold Response62.refTerm
  exact subst_all (fun _ _ _ => show TermIn P0 (.var 0 0 _) from h.ref _ _ _) _

theorem pair_in : SentIn P0 (Response62.pair C) := by
  refine ⟨every_in _ _ fun i => same_in _ (h.matrix i),every_in _ _ fun i => same_in _ (h.basis i),
    all_in _ _ fun b _ => every_in _ _ fun j => ⟨TermIn.subst (project_map' T 0) (refTerm_in h b j),
      TermIn.subst (project_map' T 1) (refTerm_in h b j)⟩,?_⟩
  apply allBlock_in
  apply allBlock_in
  apply allBlock_in
  have s (i : Nat) : Map (deep C.k (deep C.m (deep C.d P0))) (deep C.k (deep C.m (deep C.d P0)))
      (Response62.shift C i) := (((project_map' T i).raise _).raise _).raise _
  apply all_in
  intro t m
  have ht : TermIn (deep C.k (deep C.m (deep C.d P0))) t := by
    rw [deep3]
    exact h.terms t m
  exact ⟨ht.subst (s 0),ht.subst (s 1)⟩

theorem respSource_in : SrcIn P0 ⟨0,0⟩ (Response62.source C) := deepZero (pair_in h)

theorem pointTest_in (init : Bool) (n : Nat) :
    FormIn (deep C.d P0) (Response62.pointTest C init n) := by
  apply existsTuple_in
  apply existsTuple_in
  rw [deep3]
  exact ⟨graphFor_in h init,matchQ_in n (startTerms_in h)⟩

local notation "wd" => C.l.width

omit h in
theorem takeOut_map : Map (deep C.d P0) (deep (C.d+wd+C.d) P0) (Response62.takeOut C) := by
  have j : Map (deep 0 P0) (deep (0+C.d+wd) P0) (Move55.join (Initial54.skipN wd) (Initial54.skipN C.d)) :=
    joinD (skipD (0+C.d) wd) (skipD 0 C.d)
  exact (raiseD j C.d).castD (by omega) (by omega)

omit h in
theorem colMap_map : Map (deep (C.d+C.m) P0) (deep (C.d+wd+C.d+C.m) P0) (Response62.colMap C) :=
  raiseD takeOut_map C.m

omit h in
theorem outMap_map :
    Map (deep (C.d+C.m) P0) (deep (C.d+wd+C.d+C.m+C.m) P0) (Response62.outMap C) :=
  joinD (skipD _ C.m) colMap_map

omit h in
theorem inMap_map :
    Map (deep (C.d+C.m) P0) (deep (C.d+wd+C.d+C.m+C.m) P0) (Response62.inMap C) :=
  raiseD (joinD (skipD _ C.m) (joinD (skipD _ C.d) (skipD C.d wd))) C.m

theorem rawMap_in (a i k : Nat) : TermIn (deep (C.d+wd+C.d+C.m) P0) (Response62.rawMap C a i k) := by
  unfold Response62.rawMap
  simp only
  split
  · have hx : TermIn P0 (Move55.Xterm C.s k) := by
      unfold Move55.Xterm
      split
      · rename_i x y e
        exact h.tape x y (List.mem_of_getElem? e)
      · trivial
    have j : Map (deep 0 P0) (deep (0+C.d+wd) P0) (Move55.join (Initial54.skipN wd) (Initial54.skipN C.d)) :=
      joinD (skipD (0+C.d) wd) (skipD 0 C.d)
    have hh := joinD (joinD (skipD (0+C.d+wd+C.d) C.m) (skipD (0+C.d+wd) C.d)) j
    have hh' := hh.castD rfl (show 0+C.d+wd+C.d+C.m = C.d+wd+C.d+C.m by omega)
    rw [deep_zero] at hh'
    exact hx.subst hh'
  split
  · show deep _ P0 (C.m+(C.d+k)) 0 0
    exact deep_low (by omega)
  · trivial

theorem raw_in (k : Fin C.n) : TermIn (deep (C.d+wd+C.d+C.m) P0) (Response62.raw C k) :=
  subst_all (rawMap_in h) _

theorem num_in (b : B) (r : Fin (C.layout.dim b)) :
    TermIn (deep (C.d+wd+C.d+C.m) P0) (Response62.num C b r) :=
  dot_in _ _ (fun _ => slot_in _ (by omega)) (raw_in h)

theorem colTest_in (b : B) (off : Nat) : FormIn (deep (C.d+wd+C.d) P0) (Response62.colTest C b off) := by
  apply existsTuple_in
  rw [deep_deep]
  refine ⟨SentIn.subst colMap_map (graph_in h),?_,allRows_in _ _ fun r => ?_⟩
  · exact every_in _ _ fun k => ⟨dot_in _ _ (fun _ => slot_in _ (by omega)) (num_in h b),raw_in h k⟩
  · exact quotient_in (num_in h b r) ((factorTerm_in h b r).subst colMap_map) (mpositive_in _)

theorem optionTest_in (b : B) (off : Nat) :
    FormIn (deep (C.d+wd+C.d) P0) (Response62.optionTest C b off) :=
  ⟨msub_in takeOut_map (pointTest_in h false _),colTest_in h b off⟩

theorem safeTest_in (b : B) (off : Nat) :
    FormIn (deep (C.d+wd+C.d) P0) (Response62.safeTest C b off) := by
  apply existsTuple_in
  apply existsTuple_in
  rw [deep_deep,deep_deep,show C.d+wd+C.d+(C.m+C.m) = C.d+wd+C.d+C.m+C.m by omega]
  refine ⟨SentIn.subst outMap_map (graph_in h),SentIn.subst inMap_map (graph_in h),
    allRows_in _ _ fun r => allRows_in _ _ fun j => ?_⟩
  refine quotient_in ?_ ((factorTerm_in h b r).subst outMap_map) (small_in _ _ _)
  exact dot_in _ _ (fun _ => (slot_in (P := P0) _ (by omega)).subst outMap_map)
    (fun k => TermIn.subst inMap_map (show TermIn (deep (C.d+C.m) P0)
      (Term.mul (Matrix54.slot (C.layout.B b k j)) (Start61.factorTerm C b j)) from
        ⟨slot_in _ (by omega),factorTerm_in h b j⟩))

/-! Ranked moves and the whole program. -/

omit h in
theorem answer_in (t : Response55.Atoms B) (bs : List B) (n : Nat) (b : B) {f g : Nat}
    (hf : f = C.d + wd)
    (ho : ∀ c, FormIn (deep (C.d+wd+C.d) P0) (t.offer c b))
    (hp : ∀ c, FormIn (deep (C.d+wd+C.d) P0) (t.protect c)) :
    SrcIn P0 ⟨f,g⟩ (Response62.answer C t bs n b) := by
  subst hf
  exact fields_in _ ⟨dispatch_in _ _ _ fun c _ => ho c,
    allOf_in _ _ fun j _ => dispatch_in _ _ _ fun c _ => hp c⟩

omit h in
theorem reply_in (t : Response55.Atoms B) (n : Nat) {f g : Nat} (hf : f = C.d)
    (ho : ∀ c b, FormIn (deep (C.d+wd+C.d) P0) (t.offer c b))
    (hp : ∀ c, FormIn (deep (C.d+wd+C.d) P0) (t.protect c)) :
    SrcIn P0 ⟨f,g⟩ (Response62.reply C t n) :=
  fields_in _ (allOf_in _ _ fun b _ => whenAt_in _ _
    (answer_in t _ n b (by omega) (fun c => ho c b) hp))

theorem program_in (t : Response55.Atoms B) (pred : Bool) (n : Nat)
    (ho : ∀ c b, FormIn (deep (C.d+wd+C.d) P0) (t.offer c b))
    (hp : ∀ c, FormIn (deep (C.d+wd+C.d) P0) (t.protect c)) :
    SrcIn P0 ⟨0,0⟩ (Response62.program C t pred n) :=
  fields_in _ ⟨FormIn.cast (by show _ = 0 + C.d; omega) (pointTest_in h _ _),
    reply_in t n (by show 0 + C.d = C.d; omega) ho hp⟩

variable [DecidableEq B]

/-- **Generated programs.** The program installed by `Table66.compile`
reads only cells allowed to its certificate. -/
theorem compiled_in : SrcIn P0 ⟨0,0⟩ (Table66.compile C w).program :=
  ⟨ranked_in ⟨joint_in h _,respSource_in h⟩,moves_in _ _ _ fun pred n =>
    program_in h _ pred n (fun _ b => optionTest_in h b _) (fun c => safeTest_in h c _)⟩

/-- Every lowered test of a compiled certificate reads allowed cells. -/
theorem compiled_tests (q : Nat × Term) (m : q ∈ (Table66.compile C w).tests) :
    TermIn (Cells T) q.2 :=
  lowered_in T (compiled_in h) q m

end EH26.Support75
