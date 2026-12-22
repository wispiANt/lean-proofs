module

public import EH26.Goal83

/-! Carried observations are the marks of the pass which supplies them. -/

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

section found
variable {B : Type} [DecidableEq B] {a : Nat}

/-- A told test is read from an entry of the table with the same key. -/
theorem observe_found {T : Tests} {u : Menu B a} (told : Told T u.observations) {cs : List B}
    {t : Term} (mem : (cs.length,t) ∈ T) : ∃ q ∈ u.observations, q.1 = cs ∧ q.2.1 = t ∧
      Truth67.observe u cs t = if q.2.2.1 = .zero then (.zero,.empty) else q.2.2 := by
  obtain ⟨p,hp,key,term⟩ := told cs t mem
  let f := fun v : List B × Term × Field.Sign × Expr a => v.1 == cs && Field.Tree.same v.2.1 t
  have hit : f p = true := by simp [f,key,(Field.Tree.same_iff _ _).mpr term]
  cases e : u.observations.find? f with
  | none => exact absurd hit (by simpa using List.find?_eq_none.mp e p hp)
  | some q =>
    have ok := List.find?_some e
    simp only [f,Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨q,List.mem_of_find?_eq_some e,ok.1,(Field.Tree.same_iff _ _).mp ok.2,?_⟩
    unfold Truth67.observe
    rw [show u.observations.find? (fun v => v.1 == cs && Field.Tree.same v.2.1 t) = some q from e]
end found

section marks
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] {iv : P.IVT F} {c : Index → C}

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem terms_mem {T : Tests} {n : Nat} {t : Term} (mem : (n,t) ∈ T) : t ∈ Lead52.termsAt T n :=
  List.mem_map.mpr ⟨(n,t),List.mem_filter.mpr ⟨mem,beq_self_eq_true n⟩,rfl⟩

/-- **The own recipe of a pass at one term.** It gives the actual sign, and
the actual value as a fraction of its row on the stored entries. -/
theorem graph_mark (S : Supply iv c) {xs : List Index} (inc : Increasing xs) {t : Term}
    (mem : (xs.length,t) ∈ S.tests) :
    (markOf S.tape xs t).1 = (S.graph (xs.map c) t).1 ∧
      (((S.graph (xs.map c) t).2.1+1 : Nat) : Int) • (markOf S.tape xs t).2 =
        dot (S.graph (xs.map c) t).2.2 (S.new.common ++ xs.flatMap S.new.site) := by
  have e := S.exact.value xs inc
  have look := Word53.lookup (terms_mem mem)
  have right : (actual S.tests S.tape xs)[(Lead52.termsAt S.tests xs.length).idxOf t]? =
      some (markOf S.tape xs t) := by
    have : actual S.tests S.tape xs = (Lead52.termsAt S.tests xs.length).map (markOf S.tape xs) := by
      rw [actual_marks,Lead52.termsAt,List.map_map]; rfl
    rw [this,List.getElem?_map,look]
    rfl
  rw [← e] at right
  simp only [Recipe.fill,List.map_map,Function.comp_def,List.flatMap_map,List.getElem?_map,
    Option.map_eq_some_iff] at right
  obtain ⟨r,hr,eq⟩ := right
  have g : S.graph (xs.map c) t = r := by
    simp only [Supply.graph,rowOf,List.length_map]
    rw [show (S.recipe.table (xs.map c)) = S.recipe.table (xs.map fun x => c x) from rfl,hr]
    rfl
  rw [g,← eq]
  refine ⟨rfl,?_⟩
  rw [IntModule.zsmul_natCast_eq_nsmul]
  exact root_eq (Natural.divisible iv) _ r.2

/-- A zero sign has the value zero. -/
theorem value_zero (τ : Index → Tape F) (xs : List Index) (t : Term) (z : (markOf τ xs t).1 = .zero) :
    (markOf τ xs t).2 = 0 := by
  have e : t.eval (ops F) (read (xs.map τ)) = 0 := (Coeff55.sign_zero _).mp z
  change Valued.value _ (t.eval (ops F) (read (xs.map τ))) = 0
  rw [e]
  exact if_pos rfl
end marks

variable {F B C J : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [DecidableEq B] [DecidableEq C] {a : Nat}
  {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d} {x : Matrix R k d}
  {h : R.Enum.Independent x l} {iv : P.IVT F} {c : Index → C} {m : J → Menu C a}

theorem sel_inc {N : Nat} {ρ : Fin N → C} (g : Sel c ρ) {is : List (Fin N)}
    (s : is.Pairwise (· < ·)) : Increasing (is.map g.1) :=
  List.pairwise_map.mpr (s.imp fun q => g.2.1 _ _ q)

theorem sel_color {N : Nat} {ρ : Fin N → C} (g : Sel c ρ) (is : List (Fin N)) :
    (is.map g.1).map c = is.map ρ := by
  rw [List.map_map]
  exact List.map_congr_left fun i _ => congrFun g.2.2 i

/-- Observations which carry the values of the pass S j. -/
theorem observes_pass (S : J → Supply iv c) (j : J) (σ : Src C a) (graph : σ.graph = (S j).graph)
    (menu : σ.menu = m j) (up : B → C) (u : Menu B a)
    (told : Told (S j).tests u.observations) (carry : Carries o l x h σ id up u.observations) :
    Observes o l x h c (ownSides S) m up u (S j).tests (S j).tape := by
  intro N cs is s t mem
  obtain ⟨q,hq,key,term,obs⟩ := observe_found told (cs:=is.map cs) (t:=t) (by simpa using mem)
  have act (g : Sel c (up ∘ cs)) := graph_mark (S j) (sel_inc g s) (t:=t) (by simpa using mem)
  have col : is.map (up ∘ cs) = q.1.map up := by rw [key,List.map_map]
  have sg : q.2.2.1 = ((S j).graph (is.map (up ∘ cs)) t).1 := by
    rw [(carry q hq).1,Src.required,Records74.entry,graph,← col,id,term,List.map_id]
  have hs (g : Sel c (up ∘ cs)) : (markOf (S j).tape (is.map g.1) t).1 = q.2.2.1 := by
    rw [(act g).1,sel_color,sg]
  rw [obs]
  by_cases z : q.2.2.1 = .zero
  · rw [if_pos z]
    refine ⟨fun g => (hs g).trans z,?_⟩
    refine Link.congr (y:=fun _ => 0) ?_ fun g => (value_zero _ _ _ ((hs g).trans z)).symm
    exact .zero
  · rw [if_neg z]
    refine ⟨hs,?_⟩
    refine .fraction j is ((S j).graph (is.map (up ∘ cs)) t).2.1
      ((S j).graph (is.map (up ∘ cs)) t).2.2 ?_ fun g => ?_
    · have k := Filled81.carried (o:=o) (l:=l) (x:=x) (h:=h) σ id up u.observations carry hq N
        (up ∘ cs) is s (by rw [key,List.length_map]) col
      rw [graph,← col,id,term,menu] at k
      exact k
    · have k := (act g).2
      rw [sel_color,List.flatMap_map] at k
      exact k

/-- Observations which carry the constant values of the start. -/
theorem observes_start (S : J → Side (Group F)) (up : B → C) (u : Menu B a) (T : Tests)
    (τ : Index → Tape F) (typed : ∀ i, Typed .start (τ i)) (told : Told T u.observations)
    (carry : Carries o l x h (startSrc C a) id up u.observations) :
    Observes o l x h c S m up u T τ := by
  intro N cs is s t mem
  obtain ⟨q,hq,key,term,obs⟩ := observe_found told (cs:=is.map cs) (t:=t) (by simpa using mem)
  have ev (g : Sel c (up ∘ cs)) : t.eval (ops F) (read ((is.map g.1).map τ)) =
      Lean.Grind.Ring.intCast.intCast (Start66.constant t) := by
    have : τ = fun _ _ _ => 0 := by funext i j k; exact typed i j k
    rw [this]
    exact Start66.eval t _
  have mk (g : Sel c (up ∘ cs)) : markOf τ (is.map g.1) t = (.ofInt (Start66.constant t),0) := by
    simp only [markOf,ev]
    exact Prod.ext (sg_cast _) (Start66.integer _ _)
  have sg : q.2.2.1 = .ofInt (Start66.constant t) := by
    rw [(carry q hq).1,Src.required,Records74.entry,id,term]
    rfl
  have val : Truth70.eval o l x h N (is.map Fin.val) q.2.2.2 = 0 := by
    rw [(carry q hq).2 N is s (by rw [key,List.length_map])]
    simp only [Src.required,Records74.entry,startSrc]
    cases Records74.sources ([] : List (Expr a)) (Records74.joint (⟨[],[],[]⟩ : Menu C a) id)
      (q.1.map up) <;> rfl
  rw [obs]
  refine ⟨fun g => ?_,?_⟩
  · refine (congrArg Prod.fst (mk g)).trans ?_
    dsimp only
    split
    · rename_i z; exact sg.symm.trans z
    · exact sg.symm
  · refine Link.congr (y:=fun _ => 0) ?_ fun g => (congrArg Prod.snd (mk g)).symm
    split
    · exact .zero
    · rw [val]; exact .zero

end EH26.Frame.Chart83
