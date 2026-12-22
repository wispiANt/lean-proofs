module

public import EH26.EnumSpan

/-! A two-variable projection argument. The graph X = a + t b for
algebraic a,b lies on a nonzero integral bivariate polynomial. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Tree
abbrev Bi := List Z

def atT (l : Bi) (t : R) := P.H (l.map (fun p => val p t))

@[simp] theorem atT_nil (t x : R) : atT [] t x = 0 := ev_nil x
@[simp] theorem atT_step (z : Z) (l : Bi) (t x : R) :
    atT (z::l) t x = val z t + x * atT l t x := rfl

def line (a b : R) : P R := P.C a + P.X * P.C b
theorem line_eq (a b t : R) : line a b t = a + t*b := rfl

def restrictLine (a b : R) : Bi → P R
  | [] => 0
  | p::l => polynomial p + line a b * restrictLine a b l

theorem line_val (a b : R) (l : Bi) (t : R) :
    restrictLine a b l t = atT l t (line a b t) := by
  induction l with
  | nil => rw [restrictLine,atT_nil]; rfl
  | cons p l ih => rw [restrictLine,P.val_add,P.val_mul,ih]; rfl

def On (a b : R) (l : Bi) : Prop :=
  (∃ t, atT l t ≠ 0) ∧ restrictLine a b l = 0

def env (t x : R) := put (put zeroEnv (0,0) t) (0,1) x

def collect (s : Term) : Bi := (Poly.collect (0,1) s).map (coeff (0,0))

theorem collect_eq (s : Term) (t x : R) :
    atT (collect s) t x = s.eval (ops R) (env t x) := by
  unfold env
  rw [← Poly.collect_eval _ library.toRing]
  unfold atT collect
  simp only [P.val_H,List.map_map,Function.comp_def,val,eval_coeff,Poly.spec]

def runAt (t x : R) (g : Tree Bool) := run library.laws.toGround (env t x) g

theorem graph_local (a b : R) (h : ¬∃ l, On a b l) (g : Tree Bool) :
    ∃ bad : List R, ∀ t, t ∉ bad → P.Near false (line a b t)
      (fun x => runAt t x g = runAt t (line a b t) g) := by
  induction g with
  | leaf v =>
    refine ⟨[],fun t _ => ?_⟩
    obtain ⟨y,m⟩ := P.next false (line a b t)
    exact ⟨y,m,fun _ _ _ => rfl⟩
  | ask s f ih =>
    obtain ⟨u,hu⟩ := ih .neg
    obtain ⟨v,hv⟩ := ih .zero
    obtain ⟨w,hw⟩ := ih .pos
    let p := collect s
    let z := restrictLine a b p
    refine ⟨z.roots ++ u ++ v ++ w,fun t ht => ?_⟩
    simp only [List.mem_append] at ht
    have fixed : P.Near false (line a b t)
        (fun x => sg (atT p t x) = sg (atT p t (line a b t))) := by
      by_cases e : atT p t = 0
      · obtain ⟨y,r⟩ := P.next false (line a b t)
        exact ⟨y,r,fun _ _ _ => by rw [e]; rfl⟩
      · have nz : z ≠ 0 := fun k => h ⟨p,⟨t,e⟩,k⟩
        have nt : t ∉ z.roots := by grind
        have k : z t ≠ 0 := fun d => nt ((P.mem z _).mpr ⟨nz,d⟩)
        apply P.near_unit ivt false
        rw [← line_val]; exact k
    have rest (d : Sign) : P.Near false (line a b t)
        (fun x => runAt t x (f d) = runAt t (line a b t) (f d)) := by
      cases d
      · exact hu t (by grind)
      · exact hv t (by grind)
      · exact hw t (by grind)
    apply (fixed.and (rest (sign (atT p t (line a b t))))).mono
    intro x hx
    unfold runAt
    rw [run_ask,run_ask,← collect_eq,← collect_eq]
    change run library.laws.toGround _ (f (sign (atT p t x))) =
      run library.laws.toGround _ (f (sign (atT p t (line a b t))))
    rw [P.sign_eq hx.1]; exact hx.2

def graph (i j : Isolator) : Sentence := .ex 1 2
  (.both (i.pin (.var 0 0 0)) (.both (j.pin (.var 0 0 1))
    (.equal (.var 1 0 1) (.add (.var 0 0 0) (.mul (.var 1 0 0) (.var 0 0 1))))))

theorem graph_iff {i j : Isolator} {a b : R}
    (ha : ∀ y, i.accept y ↔ y = a) (hb : ∀ y, j.accept y ↔ y = b) (t x : R) :
    runAt t x (compile (graph i j)) = true ↔ x = line a b t := by
  unfold runAt
  rw [compile_iff]
  have y : env t x 0 0 1 = x := by simp [env,put]
  have z : env t x 0 0 0 = t := by simp [env,put]
  simp [graph,Sentence.holds,Isolator.pin_iff,Term.eval,extend,y,z,ha,hb]
  constructor
  · rintro ⟨M,u,v,h⟩
    rw [u,v] at h; exact h
  · intro e; exact ⟨fun _ k => if k = 0 then a else b,rfl,rfl,e⟩

theorem on_exists {a b : R} (ha : Algebraic a) (hb : Algebraic b) : ∃ l, On a b l := by
  obtain ⟨i,u⟩ := isolate ha
  obtain ⟨j,v⟩ := isolate hb
  apply Classical.byContradiction; intro h
  obtain ⟨bad,e⟩ := graph_local a b h (compile (graph i j))
  obtain ⟨t,m⟩ := P.above bad
  obtain ⟨x,r,s⟩ := (e t (fun k => lt_irrefl t (m _ k))).some
  have := (graph_iff u v t x).mp (s.trans ((graph_iff u v t _).mpr rfl))
  subst x; exact P.irr _ _ r

end EH26.Sweep.Scalar.Field.Uni.R.Enum
