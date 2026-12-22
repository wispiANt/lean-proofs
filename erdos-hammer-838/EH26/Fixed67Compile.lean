module

public import EH26.Fixed67Restore
public import EH26.Table66Chain

/-! Emit the concrete fixed payload, including the entire finite graph
of the reconstruction recipe. The table is empty away from arities of T. -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace EH26.Frame.Fixed67
open Std Trajectory Linear Cert50 Lead52 Syntax60
open Cert64 (Step Answer readAt)
variable {A B M : Type} [DecidableEq B] (C : Cert A B)

def key (l : Round A B) (cs : List B) := cs.map l.new.idxOf

theorem key_inj (l : Round A B) (cs ds : List B) (h : key l cs = key l ds) : cs = ds := by
  let f (k : Nat) := l.new[k]?.getD l.dummy
  have inv (xs : List B) : (key l xs).map f = xs := by
    have eq : f ∘ l.new.idxOf = id := by
      funext x
      simp [f,Word53.lookup (l.allB x)]
    rw [key,List.map_map,eq,List.map_id]
  exact (inv cs).symm.trans ((congrArg (List.map f) h).trans (inv ds))

def payload : Cert64.Fixed where
  shared := C.m
  common := common C
  sites := C.l.new.map (siteTest C)
  rows := (Table64.tests C).map fun z => (key C.l z.1,C.recipe.table z.1)

theorem plan_eq : (payload C).plan C.l = plan C := by
  rw [← Table66.plan_eq]
  unfold Table66.plan plan
  congr 1
  apply List.map_congr_left
  intro b h
  simp [payload,Word53.lookup h]

theorem rows_eq (cs : List B) (empty : termsAt C.priorTests cs.length = [] →
    C.recipe.table cs = []) :
    readAt (payload C).rows (key C.l cs) [] = C.recipe.table cs := by
  unfold readAt
  cases e : (payload C).rows.find? (fun z => z.1 == key C.l cs) with
  | some z =>
    have eq := List.find?_some e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have k := key_inj C.l x.1 cs (eq_of_beq eq)
    simp only [Option.map,Option.getD,k]
  | none =>
    suffices h : termsAt C.priorTests cs.length = [] from (empty h).symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t mem
    obtain ⟨⟨n,q⟩,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨m,eq⟩ := List.mem_filter.mp m
    have pair : (cs,q) ∈ Table64.tests C := List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr
      ⟨cs,by rw [show n = cs.length from eq_of_beq eq]; exact Lead52.listed cs C.l.new C.l.allB,rfl⟩⟩
    exact List.find?_eq_none.mp e _ (List.mem_map_of_mem pair) (by simp)

variable (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)
local notation "D" => Table66.raw s l a p T

def compile : Cert64.Fixed := payload D

def checked := Table66.checked s l a p T && safe D && l.new.all fun b => decide (b = l.extend (l.prior b))

theorem recipe_eq : (compile s l a p T).recipe l p = (D).recipe := by
  rw [← Table66.fixed_eq]
  have e : (Table66.fixedRecipe l (compile s l a p T) p).table = (D).recipe.table := by
    funext cs
    apply rows_eq D cs
    intro h
    change termsAt T cs.length = [] at h
    change List.map _ (termsAt T cs.length) = []
    rw [h,List.map_nil]
  exact congrArg (Recipe.mk p.oldCommon p.oldLocal) e

variable (U : Ultra Trials) [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M]
  [IsLinearOrder M] [Lean.Grind.OrderedAdd M]
  (paint : Index → B) (b : Entries M) (ms : Marks M) {n : Nat}

theorem compiled (h : checked s l a p T = true) (ok : Template D paint b n) :
    Pass62.Restores U l (compile s l a p T |>.plan l) ((compile s l a p T).recipe l p)
      T (n:=n) paint b ms (siteTest D) := by
  simp only [checked,Bool.and_eq_true] at h
  have table : Fill62.Table D := by
    rw [Table66.raw_eq _ _ _ _ _ ((Table66.checked_iff _ _ _ _ _).mp h.1.1).1]
    letI := Classical.typeDecidableEq B
    exact Table64.generated _ _ _ (Table65.bounded T)
  rw [recipe_eq,show (compile s l a p T).plan l = plan D from plan_eq D]
  exact restores D U paint b ms table (fun _ => rfl) h.1.2 ok

open Chain65 (word)

theorem deterministic (h : checked s l a p T = true)
    (P : Chain65.Prescription A M) (e : List B → Entries M)
    (ok : ∀ f, Template D (Chain65.paint l f) (e (word n (l.extend ∘ f))) n)
    (words : ∀ f, Word53.word (plan D).source
      (Value55.template (Chain65.paint l f) (Pass62.sites n) (e (word n (l.extend ∘ f)))
        (P (word n f))).report) :
    Chain65.Deterministic U (n:=n) P l ((compile s l a p T).plan l)
      ((compile s l a p T).recipe l p) T e (siteTest D) := by
  constructor
  · simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact fun x => h.2 x (l.allB x)
  · rw [show (compile s l a p T).plan l = plan D from plan_eq D]
    exact listed D
  · rw [show (compile s l a p T).plan l = plan D from plan_eq D]
    exact words
  · intro f
    exact compiled s l a p T U _ _ _ h (ok f)

end EH26.Frame.Fixed67

/- The empty selection still has a coefficient. The second check substitutes
a missing tape cell and is rejected. -/
namespace EH26.Frame.Fixed67
open Trajectory
def smokeRound : Round Unit Unit :=
  ⟨[()],[()],by simp,by simp,id,id,fun _ => rfl,(),false,0⟩

end EH26.Frame.Fixed67
