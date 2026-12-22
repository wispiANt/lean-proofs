module

public import EH26.Fixed72Job
public import EH26.Order71Marks
public import EH26.Race71Physical
public import EH26.Seed71Next
public import EH26.Support71

/-! Fixed plans are read in physical order. The seed involution cancels
the traversal direction, including in the incoming mark list. -/

@[expose] public section
namespace EH26.Frame.Fixed72
open Std Trajectory Cert50 Describe60 Pass62 Syntax60 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
open Fixed70 (front tests)
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {A B : Type} [DecidableEq B] {a k d n : Nat}
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (D : Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a)
local notation "M" => Formal Nat R
noncomputable section
def entries (n : Nat) (bs : List B) : Entries M where
  common := Seed71.common O l x h u n
  site y := ((Truth67.slots u (some (bs[ix y]?.getD D.l.dummy))).map
    (Truth70.eval O l x h n [ix y]))

theorem siteEq (f : Nat → B) (i : Nat) (hi : i < n) :
    (entries O D l x h u n (Chain65.word n f)).site (site i) =
    ((Order71.entries O l x h u false n f).site (site i)) := by
  simp [entries,Chain65.word,hi,Order71.entries,pos]

variable (old : Nat → A)
local notation "paint" => D.l.extend ∘ old
local notation "es" => entries O D l x h u n (Chain65.word n (D.l.extend ∘ old))
local notation "ms" => Order71.marks O l x h u (front D).tests D.l.back n (seed (front D) n old)
local notation "out" => Order71.marks O l x h u (Word53.lower (Fixed67.plan D).source) false n
  (D.l.extend ∘ old)

private theorem sub_eq (f : Nat → B) (us : List Index) (sub : us.Sublist (sites n))
    (extra : Marks M) :
    Value55.template (f ∘ pos false n ∘ ix) us (entries O D l x h u n (Chain65.word n f)) extra =
    Value55.template (f ∘ pos false n ∘ ix) us (Order71.entries O l x h u false n f) extra := by
  unfold Value55.template
  congr 1
  apply List.map_congr_left
  intro y hy
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp (sub.subset hy)
  rw [siteEq O D l x h u f i (List.mem_range.mp m)]

include ord in
theorem template (ok : Fixed70.shape D u = true) (supp : Race69.Supported D)
    (race : (Race71.scalar O l u D).holds (ops R) (envM x)) :
    Fixed67.Template D (Chain65.paint D.l old) es n := by
  simp only [Fixed70.shape,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  constructor
  · simpa [entries,Seed71.common] using ok.1
  · intro y _
    simp [entries,ok.2 _ (D.l.allB _)]
  · intro us sub
    let z : Cert A B := { D with l := { D.l with back := false } }
    have hit := Race71.all O ord l x h u (n:=n) (fun i => (paint) i.val) D supp race
    have eq := sub_eq O D l x h u (paint) us sub []
    change D.check (Value55.template ((paint) ∘ pos false n ∘ ix) us es []).report
    rw [eq]
    exact Race71.physical O ord l x h u z (paint) [] hit us sub

theorem mark_eq : ms = out := by
  have e : Report68.physical D.l.back n (seed (front D) n old) =
      Report68.physical false n (paint) := by
    apply List.map_congr_left
    intro i hi
    change D.l.extend (old (pos D.l.back n (pos D.l.back n i))) = D.l.extend (old i)
    rw [inv _ (List.mem_range.mp hi)]
  rw [Order71.marks,tests,e]
  rfl

variable {U : Ultra Trials} {hn : 0 < n} {div : Divisible M}
  {q : Cert64.Chain A}
  (P : Chain65.Prescription A M)

theorem report (made : Support71.Local q) (before : Chain65.Checks U hn div q P)
    (signs : Marks68.check (front D) u q = true)
    (values : Cert50.nonzero (ms) = Cert50.nonzero (P (Chain65.word n old))) :
    (Value55.template (Chain65.paint D.l old) (sites n) es (P (Chain65.word n old))).report =
      (Truth70.slate O l x h u (Report68.physical false n (paint))
        (Word53.lower (Fixed67.plan D).source)).report := by
  have sig := Order71.signs_eq O (front D) l x h u P (seed (front D) n old)
    (Support71.signEq _ _ _ made signs before _)
  rw [Incoming64.signs,Incoming64.seed_eq] at sig
  have same : (Value55.template (Chain65.paint D.l old) (sites n) es (P (Chain65.word n old))).report =
      (Value55.template (Chain65.paint D.l old) (sites n) es (ms)).report := by
    change (P (Chain65.word n old)).map Prod.fst = (ms).map Prod.fst at sig
    simp only [Value55.template,Slate.report,sig,values]
  rw [same,mark_eq]
  exact congrArg (fun v : Slate B M => v.report) ((sub_eq O D l x h u (paint) _ (.refl (sites n)) _).trans
    (Order71.template_eq O l x h u (Word53.lower (Fixed67.plan D).source) false n (paint)))

end
end EH26.Frame.Fixed72
