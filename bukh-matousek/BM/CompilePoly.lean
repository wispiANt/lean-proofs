module

public import BM.Statement
public import BM.CompileCost
public import BM.CompileThin
public import BM.Dominance
public import BM.Local

@[expose] public section

/-! A single leading coefficient must work across all increasing tuples.
The zero branch imposes no value test. On every other branch, zero
coefficients are removed before comparing their valuation coordinates. -/
namespace BM.Compile
open Std Lean.Grind EH26 EH26.Frame EH26.Trajectory BM.Lift BM.Scale
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open EH26.Valued (slot coordinate slot_eq Menu obs)

abbrev Pick (k m : Nat) := {f : Fin k → Fin m //
  ((List.finRange k).map f).Sublist (List.finRange m)}

variable {k r m d : Nat}

theorem holds_picks {G : Type} [IntModule G] [LT G] (w : Fin m → List G)
    (t : Test) (h : t.each.length = k) (y : List G) :
    t.holds y ((List.finRange m).map w) ↔ ∀ f : Pick k m,
      t.ok y ((List.finRange k).map fun i => w (f.val i)) := by
  constructor
  · intro a f
    apply a
    · simpa only [List.map_map,Function.comp_def] using f.property.map w
    simp [h]
  · intro a zs sub l
    obtain ⟨is,s,rfl⟩ := List.sublist_map_iff.mp sub
    have e : is.length = k := by simpa [h] using l
    clear h
    subst k
    have eq : (List.finRange is.length).map is.get = is := by
      apply List.ext_getElem <;> simp
    have b := a ⟨is.get,by rwa [eq]⟩
    simpa only [← Function.comp_def,← List.map_map,eq] using b

theorem keyEq_iff (a b : KeyAt k r) : keyEq a b = true ↔ a = b := by
  simp [keyEq, List.finRange, funext_iff]

theorem candidates_iff (js : List (KeyAt k r)) (s : Sign) (read : KeyAt k r → Sign)
    (idx : KeyAt k r → Nat) (P : Test → Prop) :
    (∃ ps ∈ candidates js s read idx, ∀ t ∈ ps, P t) ↔
    ((∀ j ∈ js, read j = .zero) ∧ s = .zero) ∨
    ∃ j ∈ js, read j ≠ .zero ∧ read j = s ∧
      ∀ a ∈ js, a ≠ j → read a ≠ .zero → P (cheaper (idx a) (idx j) a j) := by
  simp only [candidates,List.mem_append,or_and_right, _root_.exists_or]
  apply or_congr
  · split <;> simp_all [List.all_eq_true] <;> grind
  have maps {A B : Type} (xs : List A) (f : A → B) (p : B → Prop) :
      (∃ y ∈ xs.map f, p y) ↔ ∃ x ∈ xs, p (f x) := by
    constructor
    · rintro ⟨y,hy,t⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact ⟨x,hx,t⟩
    · rintro ⟨x,hx,t⟩
      exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,t⟩
  rw [maps]
  simp [List.mem_filter,keyEq_iff,Bool.eq_false_iff, and_assoc]
  apply exists_congr
  intro j
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h a ha ne nz => h _ a ha ne nz rfl, fun h t a ha ne nz e => e ▸ h a ha ne nz⟩

theorem read_slot (ts : List Term) (t : Term) (h : t ∈ ts) (a : Term → Sign) :
    (ts.map a)[slot t ts]?.getD .zero = a t := by
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rw [Valued.slot]
    by_cases eq : t = u
    · subst t
      rw [ite_eq_left ((Tree.same_iff ..).mpr rfl)]
      rfl
    rw [ite_eq_right (mt (Tree.same_iff ..).mp eq)]
    exact ih ((List.mem_cons.mp h).resolve_left eq)

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem signZero (x : F) : sign x = .zero ↔ x = 0 := by
  unfold sign
  split <;> grind

theorem poly_iff (ws : List (Word d)) (p : Poly k d) (seed : KeyAt k r)
    (s : Sign) (ts : List Term) (cov : polyTerms ws p seed ⊆ ts)
    (e : Env F) (w : Fin m → List (Natural.Group F)) (u : Fin m → Vec F r)
    (hu : ∀ i j, (Natural.value F).val (u i j) = coordinate (w i) j.val) :
    (∃ ps ∈ poly ws p seed s ts (ts.map (Menu.signs e)), ∀ t ∈ ps,
      t.holds (obs (Natural.value F) e ts) ((List.finRange m).map w)) ↔
    Lift.Predict ws p (fun i => Term.values (ops F) e (Local.matrix r _ i))
      (fun (f : Pick k m) i => u (f.val i)) seed s := by
  let C := fun i => Term.values (ops F) e (Local.matrix r (ws.length+1) i)
  let c := coeff ws p C
  let a := symbol ws p (Local.matrix r _)
  let idx := fun j => Valued.slot (a j) ts
  let v := Natural.value F
  let U := fun (f : Pick k m) i => u (f.val i)
  have mem (j : KeyAt k r) : j ∈ enumerate (List.finRange k) seed :=
    all_keys _ _ _ (fun i hi => False.elim (hi (by simp [List.finRange])))
  have incl (j : KeyAt k r) : a j ∈ ts := cov (List.mem_map.mpr ⟨j,mem j,rfl⟩)
  have sym (j) : (a j).eval (ops F) e = c j := symbol_eval ws p _ j e
  have read (j) : (ts.map (Menu.signs e))[idx j]?.getD .zero = sign (c j) := by
    rw [read_slot ts _ (incl j)]
    exact congrArg sign (sym j)
  have pos (j) (nz : c j ≠ 0) : coordinate (obs v e ts) (idx j) = v.val (c j) := by
    have eq := slot_eq ts _ (incl j) (fun t => Valued.value v (t.eval (ops F) e)) []
    rw [List.append_nil, sym,Valued.value,ite_eq_right nz] at eq
    exact eq
  have value (f : Pick k m) :
      cols r (fun i => w (f.val i)) = valuationCols v (dim:=fun _ => r) (U f) :=
    funext fun i => funext fun j => (hu (f.val i) j).symm
  have compare (i j : KeyAt k r) (ni : c i ≠ 0) (nj : c j ≠ 0) :
      (cheaper (idx i) (idx j) i j).holds (obs v e ts) ((List.finRange m).map w) ↔
      ∀ f : Pick k m, score v U (List.finRange k) c f i < score v U (List.finRange k) c f j := by
    rw [holds_picks w _ (k:=k) (by simp [cheaper])]
    apply forall_congr'
    intro f
    rw [cheaper_iff,pos i ni,pos j nj,value f]
    rfl
  unfold poly Predict
  dsimp only
  rw [candidates_iff]
  dsimp only [idx,a] at read
  simp only [read,ne_eq,signZero,mem,true_implies,true_and]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  constructor
  · rintro ⟨nj,sg,h⟩
    exact ⟨⟨mem j,nj,fun f i _ ne ni => (compare i j ni nj).mp (h i ne ni) f⟩,sg⟩
  · rintro ⟨⟨_,nj,h⟩,sg⟩
    exact ⟨nj,sg,fun i ne ni => (compare i j ni nj).mpr (fun f => h f i (mem i) ne ni)⟩

end BM.Compile
