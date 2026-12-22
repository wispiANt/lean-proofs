module

public import EH26.Free80
public import EH26.Round55

/-! Free columns for actual stages. The tape of a pass is coherent by the
records of that pass. Integer relations among the values of its polynomials
therefore depend only on records. Hence a recipe chosen by full colors can
be read at canonical colors, once the columns at the other colors are
replaced. The true marks are recovered on every selection. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open scoped Classical
open Std Lean.Grind Linear Trajectory Cert50 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
set_option maxHeartbeats 1000000

variable {B C F ι : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]
  {s : Schedule B} {E : EndTest B} {«recall» : C → B} {sec : B → C}
  {c : Index → C} {v : Index → Tape F}

/-- The value of one polynomial on a selection. -/
def tapeValue (v : Index → Tape F) (τ : Nat → ι → Term) (xs : List Index) (t : ι) : Group F :=
  Valued.value (Natural.value F) ((τ xs.length t).eval (ops F) (read (xs.map v)))

/-- Vanishing of a row is part of the linear type. -/
theorem cone_zero {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] {xs ys : List G} (h : cone xs = cone ys) (p : Row) (z : dot p xs = 0) :
    dot p ys = 0 := by
  have a := Iff.of_eq (congrFun h p)
  have b := Iff.of_eq (congrFun h (times (-1) p))
  unfold cone at a b
  rw [dot_neg,dot_neg] at b
  grind

theorem dot_tot {G X : Type} [IntModule G] (ts : List X) (m : X → Int) (f : X → G) :
    dot (ts.map m) (ts.map f) = tot (ts.map fun t => (m t,f t)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,dot,tot,ih]

/-- **A coherent tape is blind.** Two selections with equal records satisfy
the same integer relations among polynomial values on corresponding parts. -/
theorem blind_tape (left : ∀ b, «recall» (sec b) = b) (h : Profile s E («recall» ∘ c) v)
    (dom : Nat → ι → Prop) (τ : Nat → ι → Term) :
    Blind c (sec ∘ «recall») dom (tapeValue v τ) := by
  intro ws moves ts sub zero
  let e : Bool → Env F := fun b => read ((ws.map (if b then Prod.fst else Prod.snd)).map v)
  have colors : (ws.map Prod.fst).map («recall» ∘ c) = (ws.map Prod.snd).map («recall» ∘ c) := by
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun w hw => ?_
    have := congrArg «recall» (moves.same w hw)
    simpa only [Function.comp_apply,left] using this
  have same : Same (e true) (e false) := h.indiscernible moves.left moves.right colors
  have uni : Uniform e := by
    intro x y p
    cases x <;> cases y
    · exact Iff.rfl
    · exact (same p).symm
    · exact same p
    · exact Iff.rfl
  -- express every part through the whole selection
  have place (t) (ht : t ∈ ts) : ∃ p : Term, ∀ b : Bool,
      tapeValue v τ (t.2.1.map (if b then Prod.fst else Prod.snd)) t.2.2 =
        Valued.value (Natural.value F) (p.eval (ops F) (e b)) := by
    obtain ⟨is,hi,_⟩ := List.sublist_eq_map_getElem (sub t ht).1
    refine ⟨Subst.term (Checklist.project is) (τ t.2.1.length t.2.2),fun b => ?_⟩
    have ok := Checklist.project_ok ((ws.map (if b then Prod.fst else Prod.snd)).map v)
      (n:=ws.length) (by simp) is
    rw [Subst.eval ok]
    unfold tapeValue
    rw [List.length_map]
    congr 3
    conv => lhs; rw [hi]
    simp only [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp
  have gather : ∃ ps : List Term, ∀ b : Bool,
      ts.map (fun t => tapeValue v τ (t.2.1.map (if b then Prod.fst else Prod.snd)) t.2.2) =
        Valued.obs (Natural.value F) (e b) ps := by
    clear zero sub
    induction ts with
    | nil => exact ⟨[],fun _ => rfl⟩
    | cons t ts ih =>
      obtain ⟨p,hp⟩ := place t List.mem_cons_self
      obtain ⟨ps,hps⟩ := ih fun u hu => place u (List.mem_cons_of_mem _ hu)
      exact ⟨p::ps,fun b => by rw [List.map_cons,hp b,hps b]; rfl⟩
  obtain ⟨ps,hps⟩ := gather
  have cones := Valued.uniform_cone uni ps [] (by simp) true false
  simp only [Valued.extra,List.map_nil,List.append_nil] at cones
  rw [← hps true,← hps false] at cones
  have k := cone_zero cones (ts.map (·.1)) (by
    rw [dot_tot]
    exact zero)
  rw [dot_tot] at k
  exact k

/-- Coherence by record determines the sign row of a selection. -/
theorem signs_record (h : Profile s E («recall» ∘ c) v) (T : Tests) {xs ys : List Index}
    (x : Increasing xs) (y : Increasing ys)
    (e : xs.map («recall» ∘ c) = ys.map («recall» ∘ c)) :
    (actual T v xs).map Prod.fst = (actual T v ys).map Prod.fst := by
  let S := {zs : List Index // Increasing zs ∧ zs.map («recall» ∘ c) = xs.map («recall» ∘ c)}
  have unif : Uniform (fun z : S => read (z.val.map v)) := fun i j =>
    h.indiscernible i.2.1 j.2.1 (i.2.2.trans j.2.2.symm)
  have k := Valued.signs_eq unif ⟨xs,x,rfl⟩ ⟨ys,y,e.symm⟩
  have len : xs.length = ys.length := by simpa only [List.length_map] using congrArg List.length e
  simp only [actual,List.map_map,Function.comp_def,len]
  exact List.map_congr_left fun p _ => congrFun k p.2

/-- Read a recipe at the canonical color of each record. This is the only
recipe a packet can store for a stage. -/
def byRecord (r : Recipe C) (κ : C → C) : Recipe C :=
  ⟨r.oldCommon,r.oldLocal,fun cs => r.table (cs.map κ)⟩

theorem fill_record {G : Type} [IntModule G] (d : Divisible G) (r : Recipe C) (κ : C → C)
    (c : Index → C) (q : List G) (V : Index → List G) (xs : List Index) :
    (byRecord r κ).fill d q (xs.map fun i => (c i,V i)) =
      (r.table (xs.map (κ ∘ c))).map fun a => (a.1,root d (q ++ xs.flatMap V) a.2) := by
  simp only [Recipe.fill,byRecord,List.map_map,List.flatMap_map,Function.comp_def]

/-- The recipe `r`, read at records, returns the marks of the tape on every
selection from the common entries of b and the columns V. The columns at
canonical colors are the ones in b. -/
structure Reproduces (iv : P.IVT F) (κ : C → C) (c : Index → C) (v : Index → Tape F) (T : Tests)
    (b : Entries (Group F)) (r : Recipe C) (n : Nat) (V : Index → List (Group F)) : Prop where
  size : ∀ i, (V i).length = n
  canonical : ∀ i, κ (c i) = c i → V i = b.site i
  value : ∀ xs, Increasing xs →
    (byRecord r κ).fill (Natural.divisible iv) b.common (xs.map fun i => (c i,V i)) =
      actual T v xs

/-- **Free columns by record.** Suppose a recipe chosen by full colors
recovers the marks of a tape which is coherent by record. Then new columns
at noncanonical colors make its canonical entries alone recover the same
marks on every selection. -/
theorem reproduce (left : ∀ b, «recall» (sec b) = b) (paint : Index.painted c)
    (h : Profile s E («recall» ∘ c) v) {iv : P.IVT F} {T : Tests} {a b : Entries (Group F)}
    {r : Recipe C} (ex : Exact iv c v T a b r) {n : Nat} (size : ∀ i, (b.site i).length = n) :
    ∃ V, Reproduces iv (sec ∘ «recall») c v T b r n V := by
  let κ : C → C := sec ∘ «recall»
  have idem (x : C) : κ (κ x) = κ x := by simp only [κ,Function.comp_apply,left]
  let terms (m : Nat) := (T.filter fun p => p.1 == m).map Prod.snd
  let τ : Nat → Nat → Term := fun m j => (terms m)[j]?.getD (.int 0)
  let dom : Nat → Nat → Prop := fun m j => j < (terms m).length
  let row : List C → Nat → Threshold := fun cs j => ((r.table cs)[j]?.getD (.zero,0,[])).2
  have len (xs : List Index) : (actual T v xs).length = (terms xs.length).length := by
    simp [actual,terms]
  have mark (xs : List Index) (j : Nat) (hj : dom xs.length j) :
      ((actual T v xs)[j]?.map Prod.snd) = some (tapeValue v τ xs j) := by
    have hj' : j < (T.filter fun p => p.1 == xs.length).length := by simpa [dom,terms] using hj
    simp only [actual,tapeValue,τ,terms,List.getElem?_map,List.getElem?_eq_getElem hj',
      Option.map_some,Option.getD_some]
  have full (ys : List Index) (inc : Increasing ys) :
      (r.table (ys.map c)).length = (terms ys.length).length := by
    have k := congrArg List.length (ex.value ys inc)
    rw [len] at k
    simpa [Recipe.fill,Function.comp_def] using k
  have exact : ∀ xs, Increasing xs → (∀ i ∈ xs, κ (c i) = c i) →
      Hits c κ dom (tapeValue v τ) row b.common b.site xs := by
    intro xs inc can j hj
    have word : xs.map (κ ∘ c) = xs.map c := List.map_congr_left fun i hi => can i hi
    rw [word]
    have hj' : j < (r.table (xs.map c)).length := by rw [full xs inc]; exact hj
    have k := congrArg (fun ms => ms[j]?.map Prod.snd) (ex.value xs inc)
    simp only [Recipe.fill,List.map_map,Function.comp_def,List.getElem?_map,
      List.getElem?_eq_getElem hj',Option.map_some,List.flatMap_map] at k
    rw [mark xs j hj] at k
    rw [← Option.some.inj k,IntModule.zsmul_natCast_eq_nsmul]
    simp only [row,List.getElem?_eq_getElem hj',Option.getD_some]
    exact root_eq _ _ _
  obtain ⟨V,sz,old,hit⟩ := columns paint idem size exact
    (blind_tape left h dom τ) (Natural.divisible iv) free_ordered
  refine ⟨V,sz,old,fun xs inc => ?_⟩
  -- a canonical selection with the same records carries the row lengths and signs
  obtain ⟨ys,iy,ey⟩ := Index.word paint (xs.map (κ ∘ c))
  have lens : ys.length = xs.length := by simpa using congrArg List.length ey
  have rows : (r.table (xs.map (κ ∘ c))).length = (terms xs.length).length := by
    rw [← ey,full ys iy,lens]
  have signs : (r.table (xs.map (κ ∘ c))).map Prod.fst = (actual T v xs).map Prod.fst := by
    have k := congrArg (List.map Prod.fst) (ex.value ys iy)
    simp only [Recipe.fill,List.map_map,Function.comp_def] at k
    rw [← ey]
    refine k.trans (signs_record h T iy inc ?_)
    have := congrArg (List.map «recall») ey
    simpa only [List.map_map,Function.comp_def,κ,left] using this
  rw [fill_record]
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < (terms xs.length).length
  · have h₁ : j < (r.table (xs.map (κ ∘ c))).length := by rw [rows]; exact hj
    have h₂ : j < (actual T v xs).length := by rw [len]; exact hj
    have hs := congrArg (fun ms => ms[j]?) signs
    simp only [List.getElem?_map,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,
      Option.map_some] at hs
    have hv := mark xs j hj
    simp only [List.getElem?_eq_getElem h₂,Option.map_some] at hv
    have eq := hit xs inc j hj
    simp only [row,List.getElem?_eq_getElem h₁,Option.getD_some] at eq
    rw [List.getElem?_map,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.map_some]
    refine congrArg some (Prod.ext (Option.some.inj hs) ?_)
    refine Eq.trans ?_ (Option.some.inj hv).symm
    have k := root_eq (Natural.divisible iv) (b.common ++ xs.flatMap V)
      (r.table (xs.map (κ ∘ c)))[j].2
    rw [← eq,IntModule.zsmul_natCast_eq_nsmul] at k
    have z : (((r.table (xs.map (κ ∘ c)))[j].2.1+1 : Nat) : Int) •
        (root (Natural.divisible iv) (b.common ++ xs.flatMap V) (r.table (xs.map (κ ∘ c)))[j].2 -
          tapeValue v τ xs j) = 0 := by
      rw [AddCommGroup.sub_eq_add_neg,IntModule.zsmul_add,IntModule.zsmul_neg,
        IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,k]
      grind
    have := free_ordered _ _ (by omega) z
    change root (Natural.divisible iv) (b.common ++ xs.flatMap V)
      (r.table (xs.map (κ ∘ c)))[j].2 = tapeValue v τ xs j
    grind
  · have h₁ : (r.table (xs.map (κ ∘ c))).length ≤ j := by rw [rows]; omega
    have h₂ : (actual T v xs).length ≤ j := by rw [len]; omega
    rw [List.getElem?_map,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂,Option.map_none]

end EH26.Frame.Free80
