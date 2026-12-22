module

public import EH26.DenseRate

/-! Erase every missing recording together with any additional bad
paths. Neither this deletion rule nor its price sees a drawn tree. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Registers.Process
open Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid
variable {X P Y : Type} {k d G Z N K : Nat} {s : Laws.Source X k d} {ρ : Rat}

def charge (D : Law Y) (e : Y → Bool) := D.mean (fun x => flag (e x))

def exactTest (D : Law Y) (e : Y → Bool) : Tests Y :=
  ⟨[0],fun _ => e,fun _ => charge D e⟩

theorem test_valid (D : Law Y) (e : Y → Bool) : (exactTest D e).Valid D :=
  fun _ _ => Rat.le_refl

theorem exact_budget (D : Law Y) (e : Y → Bool) : (exactTest D e).budget = charge D e :=
  Rat.add_zero _

theorem union (D : Law Y) (e f : Y → Bool) :
    charge D (fun x => e x || f x) ≤ charge D e + charge D f := by
  unfold charge
  rw [← D.add]
  apply mono
  intro x _
  dsimp only
  generalize e x = a
  generalize f x = b
  cases a <;> cases b <;> decide +kernel

namespace Album
variable (A : Album s N P) (w : s.Sample) (bad : Grid X → Bool)

abbrev paths {s : Laws.Source X k d} (w : s.Sample) := empirical (s.mixed w).ys (s.mixed w).pos

def delete (x : Grid X) := A.exceptional x.1.1 || bad x

def tests := exactTest (paths w) (A.delete bad)

theorem expense : (A.tests w bad).budget ≤ charge s.L A.exceptional + charge (paths w) bad := by
  rw [tests,exact_budget]
  have e := union (paths w) (fun x => A.exceptional x.1.1) bad
  have a : charge (paths w) (fun x => A.exceptional x.1.1) = charge s.L A.exceptional :=
    marginal w (fun x => flag (A.exceptional x))
  rw [a] at e
  exact e

variable (l : Tape X k d K N) (p : 0 < ρ)

def screen : Pruning (Grid X) where
  xs := (s.mixed w).ys
  pos := (s.mixed w).pos
  old := s.questions w (s.mixed w) false
  fresh := s.questions w (s.mixed w) true
  B := cap k
  fewOld := s.few w _ false
  fewFresh := s.few w _ true
  ρ := ρ
  δ := (logL d:Rat)⁻¹
  new_nn := Rat.le_of_lt p
  old_nn := Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d))
  segments := (List.range N).map (s.segment w l)
  chronological := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    exact Laws.nested ..
  covered := by
    intro u hu z _
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact List.mem_range.mpr (l.bound (List.mem_range.mp ht) z.1.1)
  paths := A.tests w bad
  single := test_valid (paths w) (A.delete bad)
  discard := ⟨[],fun _ _ => false,fun _ => 0⟩
  failures := by intro i hi; contradiction

theorem screened {x : Grid X} (h : (A.screen w bad l p).erase x = false) :
    A.exceptional x.1.1 = false ∧ bad x = false := by
  have b : (A.screen w bad l p).fail x = false := (Bool.or_eq_false_iff.mp h).2
  exact Bool.or_eq_false_iff.mp (show A.delete bad x = false from by
    simpa only [Pruning.fail,screen,tests,exactTest,List.any_cons,List.any_nil,Bool.or_false] using b)

end Album
end EH26.Dense
