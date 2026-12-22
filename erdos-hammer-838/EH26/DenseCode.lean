module

public import EH26.DenseBlocks
public import EH26.DenseEntropy

/-! Assign each reported row its unique surviving letter. In the padded
convention the leftmost representative owns the residual mass. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core EH25.Geo EH25.Opt Registers Dense
variable {X : Type} {k d Z : Nat} {s : Source X k d} {w : s.Sample}
  (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)

open Classical in
def index (x : Grid X) :=
  if h : x ∈ z.sample i p t then (z.complete i p t h).choose else 0

theorem index_ok {x : Grid X} (hx : x ∈ z.sample i p t) :
    z.index i p t x ≤ z.last i p t ∧ z.rep i p t (z.index i p t x) = x := by
  classical
  rw [index,dif_pos hx]
  exact (z.complete i p t hx).choose_spec

def letter (x : Grid X) := Code.letter (z.index i p t x)

theorem letter_ok (x : Grid X) (hx : x ∈ z.sample i p t) :
    z.letter i p t x ∈ padded (Extract.letters k) := by
  rw [letter,Extract.letters,Code.in_letters _ (cap_pos k),Code.rank_letter]
  exact Nat.lt_of_le_of_lt (z.index_ok i p t hx).1 (z.last_bound i p t)

def distribution := Dense.weights (z.sample i p t) (z.letter i p t)

theorem normalized : Law (Extract.letters k) (z.distribution i p t) :=
  Dense.valid _ _ (z.sample_pos i p t) (z.letter_ok i p t)

theorem concentrated :
    ((Extract.letters k).all fun j => decide (j < z.last i p t) ||
      decide (z.distribution i p t j = 0)) = true := by
  apply List.all_eq_true.mpr
  intro j _
  by_cases h : j < z.last i p t
  · simp [h]
  · suffices z.distribution i p t j = 0 by simp [this]
    apply Dense.off
    intro x hx e
    have u := congrArg Code.rank e
    rw [letter,Code.rank_letter,Code.rank] at u
    have := (z.index_ok i p t hx).1
    omega

variable (G : Nat) (hz : 0 < Z) (hours : s.slots = List.range ((k-1)*Z))

theorem interpret (j : Nat) {x y : Grid X} (hx : x ∈ z.sample i p t) (hy : y ∈ z.sample i p t) :
    (z.blocks i p t G hz hours).code.prior j (z.letter i p t x) =
      (z.blocks i p t G hz hours).code.prior j (z.letter i p t y) ↔
    z.name i ((k-1)*Z-j*Z) t x = z.name i ((k-1)*Z-j*Z) t y := by
  obtain ⟨a,e⟩ := z.index_ok i p t hx
  obtain ⟨b,f⟩ := z.index_ok i p t hy
  rw [← Extract.rank_eq,Code.prior,Code.prior,letter,letter]
  simp only [Code.rank_letter]
  let B := z.blocks i p t G hz hours
  rw [Dense.stage (B:=B) a b]
  change z.name i _ t (z.rep i p t (z.index i p t x)) =
    z.name i _ t (z.rep i p t (z.index i p t y)) ↔ _
  rw [e,f]

theorem terminal (hours : s.slots = List.range ((k-1)*Z))
    {x y : Grid X} (hx : x ∈ z.sample i p t) (hy : y ∈ z.sample i p t) :
    z.letter i p t x = z.letter i p t y ↔
    z.name i ((k-1)*Z) t x = z.name i ((k-1)*Z) t y := by
  obtain ⟨a,e⟩ := z.index_ok i p t hx
  obtain ⟨b,f⟩ := z.index_ok i p t hy
  have hz : ∀ u v, u < v → v ≤ z.last i p t →
      z.name i ((k-1)*Z) t (z.rep i p t u) ≠ z.name i ((k-1)*Z) t (z.rep i p t v) :=
    fun _ _ h l => z.finish i p t hours h l
  rw [← Extract.rank_eq,letter,letter,Code.rank_letter,Code.rank_letter]
  constructor
  · intro g
    rw [g,f] at e
    rw [e]
  · intro g
    rcases Nat.lt_trichotomy (z.index i p t x) (z.index i p t y) with lt|eq|gt
    · exact False.elim (hz _ _ lt b (by rw [e,f,g]))
    · exact eq
    · exact False.elim (hz _ _ gt a (by rw [e,f,g]))

end EH26.Laws.Source.Cohort
