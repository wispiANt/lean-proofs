module

public import EH26.Syntax60

/-! A word program and the dominance tests on one report consult finitely
many linear rows. The list depends on the colors, signs and sizes, but
not on the linear type. -/

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Finite75
open Std Lean.Grind Linear Cert50
open Valued.Indexed hiding Source
open scoped Classical

def Local (P : (Row → Prop) → Prop) : Prop :=
  ∃ ts : List Row, ∀ a b : Row → Prop, (∀ p ∈ ts, a p ↔ b p) → (P a ↔ P b)

theorem Local.const (q : Prop) : Local fun _ => q := ⟨[],fun _ _ _ => Iff.rfl⟩

theorem Local.not {P} (h : Local P) : Local fun a => ¬P a := by
  obtain ⟨ts,ok⟩ := h
  exact ⟨ts,fun a b e => not_congr (ok a b e)⟩

theorem Local.and {P Q} (h : Local P) (k : Local Q) : Local fun a => P a ∧ Q a := by
  obtain ⟨ts,ok⟩ := h
  obtain ⟨us,ko⟩ := k
  exact ⟨ts++us,fun a b e => and_congr (ok a b fun p m => e p (List.mem_append_left _ m))
    (ko a b fun p m => e p (List.mem_append_right _ m))⟩

theorem Local.all {J : Type} (js : List J) {P : J → (Row → Prop) → Prop} (h : ∀ j ∈ js, Local (P j)) :
    Local fun a => ∀ j ∈ js, P j a := by
  induction js with
  | nil => exact ⟨[],fun _ _ _ => by simp⟩
  | cons j js ih =>
    simp only [List.forall_mem_cons]
    exact (h j List.mem_cons_self).and (ih fun k m => h k (List.mem_cons_of_mem _ m))

theorem Local.some {J : Type} (js : List J) {P : J → (Row → Prop) → Prop} (h : ∀ j ∈ js, Local (P j)) :
    Local fun a => ∃ j ∈ js, P j a := by
  obtain ⟨ts,ok⟩ := (Local.all js fun j m => (h j m).not).not
  exact ⟨ts,fun a b e => by simpa using ok a b e⟩

theorem Local.congr {P Q : (Row → Prop) → Prop} (h : Local P) (e : ∀ a, P a ↔ Q a) : Local Q := by
  obtain ⟨ts,ok⟩ := h
  exact ⟨ts,fun a b t => (e a).symm.trans ((ok a b t).trans (e b))⟩

/-- Evaluation of a menu consults only its stored rows. -/
theorem menu (s : Sweep.Scalar.Term → Sweep.Scalar.Field.Sign) (c k : Row → Bool) {A : Type} (t : Valued.Menu A)
    (b : ∀ p ∈ t.rows, c p = k p) : t.run s c = t.run s k := by
  induction t with
  | leaf => rfl
  | signAt t f ih =>
    apply ih
    intro p hp
    apply b
    simp only [Valued.Menu.rows,List.mem_append]
    cases h : s t <;> rw [h] at hp <;> simp [hp]
  | query p y n ih jh =>
    simp only [Valued.Menu.rows,List.mem_cons,List.mem_append] at b
    simp only [Valued.Menu.run,b p (.inl rfl),ih fun q hq => b q (.inr (.inl hq)),
      jh fun q hq => b q (.inr (.inr hq))]

variable {C : Type}

def with' (r : Report C) (a : Row → Prop) : Report C := ⟨r.colors,r.signs,r.sizes,a⟩

theorem env (r : Report C) (lin : Row → Prop) {n : Nat} (a : Valued.Indexed.Key Unit) (is : List (Fin n)) :
    Word53.env (with' r lin) a is = Word53.env r a is := by
  induction a generalizing is with
  | base => rfl
  | pair k l u ih jh => simp only [Word53.env,ih,jh]

theorem atom (T : Tests) (r : Report C) {n : Nat} (a : Valued.Indexed.Key Unit) (is : List (Fin n)) (q : Code) :
    Local fun lin => Valued.Indexed.tests (Word53.table T (with' r lin)) a is q := by
  let look := fun row : Row => Word53.combine (q.observations.map (fun p =>
    (Word53.address T r (Word53.cover is,Word53.specialize a is p)).2) ++
      Valued.targets (Word53.env r a is) 0 row.length) row
  refine ⟨q.menu.rows.map look,fun s t e => ?_⟩
  unfold Valued.Indexed.tests Table.check
  apply iff_of_eq
  apply congrArg (· = true)
  apply menu
  intro p hp
  have h := e (look p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp only [Word53.table,env]
  exact decide_eq_decide.mpr h

theorem holds {B : Type} (T : Tests) (r : Report C) {n : Nat} (g : B → List (Fin n) → Prop)
    (p : Valued.Indexed.Index Unit B Code) (ρ : Nat → Fin n) :
    Local fun lin => p.holds g (Valued.Indexed.tests (Word53.table T (with' r lin))) ρ := by
  induction p generalizing ρ with
  | literal b => exact .const _
  | guard b is => exact .const _
  | atom a is q => exact atom T r a _ q
  | neg p ih => exact (ih ρ).not
  | both p q ih jh => exact (ih ρ).and (jh ρ)
  | block m p ih =>
    apply (Local.some (Lead52.patterns (List.finRange n) m)
      fun xs _ => ih (stack m (fun i => xs[i]?.getD (ρ 0)) ρ)).congr
    intro lin
    constructor
    · rintro ⟨xs,_,h⟩
      exact ⟨_,h⟩
    · rintro ⟨x,h⟩
      refine ⟨(List.range m).map x,?_,?_⟩
      · have := Lead52.listed ((List.range m).map x) (List.finRange n) Word53.listed
        simpa using this
      · have e : stack m (fun i => ((List.range m).map x)[i]?.getD (ρ 0)) ρ = stack m x ρ := by
          funext i
          unfold stack
          split
          · rename_i lt; simp [lt]
          · rfl
        rw [e]; exact h

theorem word (T : Tests) (p : Rank54.Program C) (r : Report C) :
    Local fun lin => Rank54.word T p (with' r lin) := by
  apply (Local.all (List.finRange r.colors.length)
    fun i _ => holds T r (Rank54.guards r.colors.get) (p.compile ()) fun _ => i).congr
  intro lin
  exact ⟨fun h i => h i (Word53.listed i),fun h i _ => h i⟩

end EH26.Frame.Finite75
