module

public import EH26.Earlier54
public import EH26.Search57Decoder

/-! Locality at the actual ranked report. Evaluate order guards on sorted
roles, and color guards by projecting the roles through the color list.
Only atom queries occurring in the program need a locality proof. -/

@[expose] public section
namespace EH26.Frame.Search57
open Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {C : Type} {n : Nat}

inductive Guard (C : Type) where
  | earlier (back : Bool)
  | paint (f : List C → Bool)

def Guard.meaning : Guard C → List (Nat × C) → Prop
  | .earlier b => Rank54.guard b
  | .paint f => fun xs => f (xs.map Prod.snd) = true

def Guard.evaluate : Guard C → Pattern C → Sentence
  | .earlier b, p => .truth (match p.order with
    | [i,j] => if b then decide (j < i) else decide (i < j)
    | _ => false)
  | .paint f, p => .truth (f (p.order.filterMap fun i => p.colors[i.val]?))

variable (cs : Sweep.Enum C) (e : Env R) (c : Fin n → C)

theorem Guard.correct (g : Guard C) (p : Pattern C) (xs : List (Fin n))
    (h : Occurs p c xs) :
    (g.evaluate p).holds (ops R) e ↔ Rank54.guards c g.meaning xs := by
  obtain ⟨y,inc,a,rfl⟩ := h
  cases g with
  | paint f =>
    have eq (i : Fin p.r) : p.colors[i.val]? = some (c (y i.val)) := by
      rw [← a]
      simp [args,i.isLt]
    simp [evaluate,Sentence.holds,eq,Rank54.guards,meaning,Function.comp_def]
  | earlier b =>
    have ord (i j : Fin p.r) : i < j ↔ (y i.val).val < (y j.val).val := by
      have step (u v : Fin p.r) (lt : u < v) : (y u.val).val < (y v.val).val := by
        have k := List.pairwise_iff_getElem.mp inc u.val v.val
          (by simp [args]) (by simp [args]) lt
        simpa [args,Fin.lt_def] using k
      refine ⟨step i j,fun k => ?_⟩
      rcases Nat.lt_trichotomy i.val j.val with l|l|l
      · exact l
      · rw [l] at k; omega
      · have := step j i l; omega
    rw [evaluate]
    generalize p.order = os
    match os with
    | [] | [_] | [_,_] | _::_::_::_ =>
      cases b <;> simp [Sentence.holds,Rank54.guards,meaning,
        Rank54.guard,Rank54.before,ord]

theorem read_iff (ρ : Nat → Fin n) (f : Pattern C → Sentence) (xs : List (Fin n))
    (P : Prop) (locality : ∀ p ∈ patterns cs xs.length, Occurs p c xs →
      ((f p).holds (ops R) e ↔ P)) : read cs e c f xs ↔ P := by
  constructor
  · rintro ⟨p,m,h,k⟩
    exact (locality p m h).mp k
  intro h
  obtain ⟨p,m,a⟩ := covers cs c xs ρ
  exact ⟨p,m,a,(locality p m a).mpr h⟩

abbrev Atoms (C : Type) := Valued.Indexed.Key Unit → Code → Pattern C → Sentence

def oracle (f : Atoms C) : Oracle C (Guard C) := ⟨Guard.evaluate,f⟩

def erase : Program (Guard C) → Program (List (Nat × C) → Prop)
  | .literal b => .literal b
  | .guard g is => .guard g.meaning is
  | .atom k is q => .atom k is q
  | .neg p => .neg (erase p)
  | .both p q => .both (erase p) (erase q)
  | .block k p => .block k (erase p)

variable (f : Atoms C) (r : Cert50.Report C) (T : Cert50.Tests)

def Local (p : Program (Guard C)) :=
  Uses (fun k m q => ∀ xs : List (Fin r.colors.length), xs.length = m →
    ∀ a ∈ patterns cs m, Occurs a r.colors.get xs →
      ((f k q a).holds (ops R) e ↔ tests (Word53.table T r) k xs q)) p

theorem ranked (p : Program (Guard C)) (loc : Local cs e f r T p)
    (ρ : Nat → Fin r.colors.length) :
    run cs (oracle f) e r.colors.get p ρ ↔
    (erase p).holds (Rank54.guards r.colors.get) (tests (Word53.table T r)) ρ := by
  unfold run
  induction p generalizing ρ with
  | literal => rfl
  | guard g is =>
    exact read_iff cs e _ ρ g.evaluate _ _ (fun a _ h => g.correct e _ _ _ h)
  | atom k is q =>
    exact read_iff cs e _ ρ (f k q) _ _ (by rw [List.length_map]; exact loc _ (List.length_map _))
  | neg _ ih => exact not_congr (ih loc ρ)
  | both _ _ ih jh => exact and_congr (ih loc.1 ρ) (jh loc.2 ρ)
  | block _ _ ih => exact exists_congr fun _ => ih loc _

theorem report_iff (p : Program (Guard C)) (loc : Local cs e f r T p)
    (q : Rank54.Program C) (eq : erase p = q.compile ()) :
    (∀ i, run cs (oracle f) e r.colors.get p (fun _ => i)) ↔ Rank54.word T q r := by
  unfold Rank54.word Rank54.run
  rw [← eq]
  exact forall_congr' fun i => ranked cs e f r T p loc (fun _ => i)

end EH26.Frame.Search57
