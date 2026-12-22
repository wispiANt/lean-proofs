module

public import EH26.Race71Physical

/-! Apply the ordered truth and race checks to physical chain reports. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Join71
open Std Lean.Grind Trajectory Cert50 Syntax60 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Chain65 (Prescription word)
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {A B D J L : Type} [DecidableEq B] {n k d a c r : Nat}
  (o : Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid o)
  (C : Cert A B) (U : Ultra Trials) (hn : 0 < n)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a)
local notation "M" => Formal Nat R

private theorem sub_eq (back : Bool) (n : Nat) (f : Nat → B)
    (us : List Index) (sub : us.Sublist (sites n))
    (es es' : Entries M) (ms ms' : Marks M)
    (common : es.common = es'.common)
    (atSite : ∀ i, i < n → es.site (site i) = es'.site (site i))
    (obs : ms = ms') :
    Value55.template (f ∘ pos back n ∘ ix) us es ms =
      Value55.template (f ∘ pos back n ∘ ix) us es' ms' := by
  simp only [Value55.template,common,obs]
  congr 1
  apply List.map_congr_left
  intro y hy
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp (sub.subset hy)
  rw [atSite i (List.mem_range.mp m)]

variable (w : WordData B (Formal Nat R))
  (common : ∀ f, (w.entries f).common = (Order71.entries o l x h u C.l.back n f).common)
  (atSite : ∀ f i, i < n → (w.entries f).site (Pass62.site i) =
    ((Order71.entries o l x h u C.l.back n f).site (Pass62.site i)))
  (obs : ∀ f, w.marks f = (Order71.marks o l x h u C.tests C.l.back n f))
  (races : ∀ f : Nat → B, Race68.holds x (Race71.allTests (n:=n) o l u
      (fun i => f (pos C.l.back n i.val)) C.races))
  (valid : ∀ f, Rank54.word C.tests C.program (Truth70.slate o l x h u (Report68.physical C.l.back n f) C.tests).report)

include ord common atSite races in
theorem selected (f : Nat → B) (us : List Index) (sub : us.Sublist (sites n)) :
    C.check (Value55.template (f ∘ pos C.l.back n ∘ ix) us (w.entries f) []).report := by
  rw [sub_eq C.l.back n f us sub _ _ [] [] (common f) (atSite f) rfl]
  exact Race71.physical o ord l x h u C f _ (races f) us sub

include ord common atSite obs races valid in
theorem full (f : Nat → B) :
    let z := (Value55.template (f ∘ pos C.l.back n ∘ ix) (sites n) (w.entries f) (w.marks f)).report
    Rank54.word C.tests C.program z ∧ C.check z := by
  dsimp only
  rw [sub_eq C.l.back n f _ (.refl _) _ _ _ _ (common f) (atSite f) (obs f)]
  refine ⟨?_,Race71.physical o ord l x h u C f _ (races f) _ (.refl _)⟩
  rw [Order71.template_eq]
  exact valid f

variable [DecidableEq A] (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (p : Cert64.Step) (T : Tests) (base : Cert64.Base) (block : Block base.rows base.cols)
  (m : base.pattern.Data) (ts : List Cert64.Step) (endTests : Tests)
  (jobs : List (Truth65.Job base.alphabet))
local notation "P" => Table65.pass s z ans p T

include ord in
theorem verified (check : Table66.checked s z ans p T = true) (size : p.alphabet ≤ base.alphabet)
    (ok : (Truth65.assemble base ts endTests jobs).description.Accepts m)
    (included : Truth70.job o s z ans p T base block u ∈ jobs)
    (mem : block ∈ base.lists) (f : Nat → B) :
    Rank54.word (P).tests (P).program (Truth70.slate o block m (ok.1.2.1 block mem) u
      (Report68.physical (P).l.back n f) (P).tests).report :=
  (Truth70.validate o s z ans p T base block u _ m ts endTests jobs ord check size ok included mem).2

end EH26.Frame.Join71
