module

public import EH26.LawsBayes
public import EH26.LawsSplit

/-! Ordinary records and their chain kernels. An instant has a fixed
band, with constant cell and trivial draws permitted on inactive paths.
Time is ordered after padding each observation by the band index. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers
variable {X A : Type} {k d : Nat}

structure Source (X : Type) (k d : Nat) where
  F : Band.Frame k d
  L : Law X
  label : X → Point
  legal : ∀ x, Occurs L x → label x ∈ F.pts
  slots : List Nat
  unique : slots.Nodup
  inst : Nat → List Nat
  sorted : (slots.map inst).flatten.Pairwise (· < ·)
  band : Nat → Nat
  valid : ∀ i ∈ (slots.map inst).flatten, band i < F.q
  hist : Nat → X → Nat
  cell : Nat → X → Nat
  m : X → Nat → Law Nat
  first : X → Nat
  reg : Nat → X → Nat
  full : X → Nat
  sees : ∀ i ∈ (slots.map inst).flatten, ∀ x, Occurs L x → ∀ y, Occurs L y →
    reg i x = reg i y → first x = first y
  reads : ∀ i ∈ (slots.map inst).flatten, ∀ x, Occurs L x → ∀ y, Occurs L y →
    full x = full y → reg i x = reg i y
  refines : ∀ i ∈ (slots.map inst).flatten, ∀ j ∈ (slots.map inst).flatten, i < j →
    ∀ x, Occurs L x → ∀ y, Occurs L y → hist j x = hist j y → hist i x = hist i y ∧
    (reg j x = reg j y → reg i x = reg i y)
  locality : ∀ i ∈ (slots.map inst).flatten, ∀ x, Occurs L x → ∀ y, Occurs L y →
    hist i x = hist i y → cell i x = cell i y → m x i = m y i
  cross : ∀ i ∈ (slots.map inst).flatten, ∀ x, Occurs L x → ∀ y, Occurs L y →
    hist i x = hist i y → ∀ γ, Occurs (m x i) γ → Occurs (m y i) γ →
    cell i x < cell i y → (label x).x < (label y).x ∧ F.edge (label x) (label y) = band i
  prior : ∀ i ∈ (slots.map inst).flatten, ∀ j ∈ (slots.map inst).flatten, i < j →
    band i = band j → ∀ x, Occurs L x → ∀ y, Occurs L y → hist j x = hist j y →
    (label x).x < (label y).x → F.edge (label x) (label y) = band j → cell i x = cell i y

def code [DecidableEq A] (xs : List X) (a : X → A) (x : X) := (xs.map a).idxOf (a x)

theorem code_eq [DecidableEq A] (xs : List X) (a : X → A) {x y : X}
    (hx : x ∈ xs) (hy : y ∈ xs) : code xs a x = code xs a y ↔ a x = a y := by
  unfold code
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have r {b : A} {as : List A} (hb : b ∈ as) : as[as.idxOf b]? = some b := by
    induction as with
    | nil => contradiction
    | cons c cs ih =>
      by_cases h : c = b
      · subst c; simp
      · simp [List.idxOf_cons,cond_eq_if,h,ih ((List.mem_cons.mp hb).resolve_left (Ne.symm h))]
  have t := r (List.mem_map_of_mem (f:=a) hx)
  rw [e,r (List.mem_map_of_mem (f:=a) hy)] at t
  exact (Option.some.inj t).symm

namespace Source
variable (s : Source X k d)

def times := (s.slots.map s.inst).flatten
def prev (i : Nat) (pick : Nat → Bool) :=
  s.times.filter fun j => decide (j < i) && pick (s.band j)

theorem nd : s.times.Nodup := s.sorted.imp (fun e => Nat.ne_of_lt e)

theorem prev_mem {j i : Nat} {p : Nat → Bool} :
    j ∈ s.prev i p ↔ j ∈ s.times ∧ j < i ∧ p (s.band j) = true := by simp [prev]

theorem past_sub {i : Nat} (hi : i ∈ s.times) (p : Nat → Bool) :
    (s.prev i p ++ [i]).Sublist s.times := by
  have ord : s.times.Pairwise (· < ·) := s.sorted
  unfold prev
  generalize s.times = is at *
  induction is with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨lt,u⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hi with rfl|h
    · have e : (js.filter fun t => decide (t < i) && p (s.band t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht
        simp [Nat.not_lt_of_ge (Nat.le_of_lt (lt t ht))]
      simp [e]
    · rw [List.filter_cons]
      split
      · exact .cons_cons j (ih h u)
      · exact .cons j (ih h u)

abbrev Sample := Census s.L s.m s.times

theorem exists_sample : Nonempty s.Sample := census ..

end Source
end EH26.Laws
