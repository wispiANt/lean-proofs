module

public import EH26.AssembleStages
public import EH26.Forward56
public import EH26.Round55
public import EH26.Support56Maps
public import EH26.Transition56Base
public import EH26.Visit56

/-! Lift one deterministic plan, choose its shared packet, then
choose the moves for all physical positions before traversal. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Terminal57.Fixed
open Std Lean.Grind Linear Trajectory Cert50 Valued
open EH25.SweepOnline EH26.Sweep.Scalar
open Valued.Indexed hiding Index Source
open Det53 Forward56
variable {F C I G : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [IntModule G] [LT G] [LE G]
  [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] (ν : Valuation F G)

theorem bind_eq (p : Word53.Source C) (n : Nat) :
    bindF n p = Sweep53.fields n p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bindF,Sweep53.fields,ih]

theorem clauses_iff (ls : List (C × Nat × Formula)) (w : World Unit I F G)
    (c : I → C) (ρ : Nat → I) :
    (clauses ls).holds ν w (fun g is => g (is.map c)) ρ ↔
      ∀ n f, (c (ρ 0),n,f) ∈ ls →
        ∃ xs : List F, xs.length = n ∧ eval ν (bindWorld w xs (.base ()) [ρ 0]) f := by
  induction ls with
  | nil => simp [clauses,Indexed.Source.holds]
  | cons a ls ih =>
    obtain ⟨b,n,f⟩ := a
    simp only [clauses,Indexed.Source.holds,List.map_cons,List.map_nil,List.cons.injEq,
      bind_eq,fields_iff,ih,List.mem_cons,Prod.mk.injEq,and_true,_root_.not_and,Classical.not_not]
    constructor
    · rintro ⟨head,tail⟩ n' f' (⟨e,rfl,rfl⟩|h)
      · exact head e
      · exact tail _ _ h
    · exact fun h => ⟨fun e => h n f (.inl ⟨e,rfl,rfl⟩),fun m q k => h m q (.inr k)⟩

theorem decode (law : Laws ν) (p : Plan C) (c : Index → C) (v : Index → Tape F)
    (a : Entries G) (xs : List Index) (i₀ : Fin xs.length)
    (pass : Word53.word p.source (Value55.selected ν (Word53.lower p.source) c v a xs).report) :
    ∃ y : List F, y.length = p.shared ∧
      let w := bindWorld (world (Value55.data xs v a)) y
      eval ν (w (.base ()) []) p.common ∧
      ∀ i : Fin xs.length, ∀ n f, (c (xs.get i),n,f) ∈ p.sites →
        ∃ zs : List F, zs.length = n ∧ eval ν (bindWorld w zs (.base ()) [i]) f := by
  have h := (Value55.word_iff ν law p.source c v a xs).mp pass i₀
  simp only [Plan.source,bind_eq,fields_iff,Indexed.Source.holds,_root_.not_exists,
    Classical.not_not,clauses_iff,Indexed.stack,show 0 < 1 by decide,if_true] at h
  obtain ⟨y,len,k,r⟩ := h
  exact ⟨y,len,k,fun i => r (fun _ => i)⟩

variable {A B : Type} (U : Ultra Trials) {cap : Trials → Nat} (tall : Tall U cap)
  (d : Divisible G) (p : Plan C) (paint : Index → C) (tape : Index → Tape (Scalar U))
  (xs : List Index) (b : Entries G) (ms : Marks G)
  (l : Round A B) (r : Nat → A) (ps : List Nat) (v : Nat → Tape (Scalar U))
  (goal : Goal B (Scalar U))
local notation "T" => Word53.lower p.source
local notation "obs" => List.flatMap (Value55.actual (valuation U) T tape) (parts xs)
local notation "rep" => Slate.report (Value55.template paint xs b ms)
local notation "path" => orient l.back ps

/- The application-specific obligation is the implication from the
common and local formulas to the next boundary. No strategy or joint
choice of moves is required of that implication. -/
include tall d in
theorem step
    (signs : (obs).map Prod.fst = ms.map Prod.fst)
    (same : cone (Cert50.nonzero (obs)) = cone (Cert50.nonzero ms))
    (pass : Word53.word p.source rep)
    (unique : ∀ i ∈ path, ∀ b, l.prior b = r i → b = l.extend (r i))
    (site : Nat → Fin xs.length) (test : Nat → Formula)
    (listed : ∀ i ∈ path, (paint (xs.get (site i)),l.width,test i) ∈ p.sites)
    (sound : ∀ a : Entries (Gamma U),
      (Value55.selected (valuation U) T paint tape a xs).report = rep →
      ∀ y : List (Scalar U), y.length = p.shared →
      let w := bindWorld (world (Value55.data xs tape a)) y
      eval (valuation U) (w (.base ()) []) p.common →
      ∀ z : Nat → Vec (Scalar U) l.width,
        (∀ i ∈ path, eval (valuation U) (bindWorld w (List.ofFn (z i)) (.base ()) [site i])
          (test i)) →
        let ts : l.Trace (Scalar U) := (path).map fun i => ⟨i,z i,l.extend (r i)⟩
        goal (l.records ts) (l.update v ts)) :
    l.Step r U ps v goal := by
  obtain ⟨a,eq⟩ := Value55.lift_report U tall d T paint tape xs b ms signs same
  rw [← eq] at pass
  obtain ⟨y,len,common,all⟩ := decode (valuation U) (Valued.second U tall) p paint tape a xs
    (site 0) pass
  let w := bindWorld (world (Value55.data xs tape a)) y
  have localMove (i : Nat) : ∃ z : Vec (Scalar U) l.width, i ∈ path →
      eval (valuation U) (bindWorld w (List.ofFn z) (.base ()) [site i]) (test i) := by
    by_cases mem : i ∈ path
    · obtain ⟨zs,hz,k⟩ := all (site i) _ _ (listed i mem)
      let z : Vec (Scalar U) l.width := fun j => zs.get (j.cast hz.symm)
      have sameZ : List.ofFn z = zs := by apply List.ext_getElem <;> simp [z,hz]
      exact ⟨z,fun _ => by rw [sameZ]; exact k⟩
    exact ⟨fun _ => 0,fun h => False.elim (mem h)⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice localMove
  exact .fixed ⟨z,unique,sound a eq y len common z hz⟩

end EH26.Frame.Terminal57.Fixed
