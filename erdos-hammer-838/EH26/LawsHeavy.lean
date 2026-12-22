module

public import EH26.LawsBoundary

/-! Two surviving representatives with common entrance and distinct
exits automatically meet the integer split threshold. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X A : Type} {k d K S C G : Nat} {ρ : Rat}

theorem lower [DecidableEq A] {T : Law X} {xs : List X} (h : Counted T xs id)
    (a : X → A) {x : X} {r : Rat} (hx : (x,r) ∈ T.atoms) :
    (xs.length:Rat)*r ≤ freq xs a (a x) := by
  let f (y : X) : Rat := if a y = a x then 1 else 0
  change _ ≤ total xs (fun y => f (id y))
  rw [← h.actual]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  rw [Law.mean,sum_total]
  have nn : ∀ y ∈ T.atoms, 0 ≤ y.2*f y.1 := by
    intro y hy
    apply Rat.mul_nonneg (Rat.le_of_lt (T.positive y hy))
    unfold f; split <;> grind
  have m := Cutting.item_le nn hx
  simpa [f] using m

namespace Source.Cohort
variable {s : Source X k d} {w : s.Sample} {z : s.Cohort w} (i : s.Class w)
  (h : z.Setup G S ρ) (l : Tape X k d K S) (b : s.Checks w K S C)

abbrev Setup.cut := s.pruning w l b h.pos

def live (t : z.u.T i) := alive (h.cut l b) (z.tree i t) (z.rows i t)

theorem heavy {t : z.u.T i} {x : Grid X} (hx : x ∈ live i h l b t)
    (a : Grid X → Nat × Nat) : (z.N i:Rat)*ρ ≤ freq (z.rows i t) a (a x) := by
  have u := (alive_sub (h.cut l b) (z.tree i t) (z.rows i t)).subset hx
  obtain ⟨r,v⟩ := z.occurs i u
  have e : (h.cut l b).erase x = false := by
    unfold live alive at hx
    split at hx
    · contradiction
    · simpa using (List.mem_filter.mp hx).2
  have p : ρ ≤ r := (h.cut l b).retained_mass (z.generated i t) v e
  rw [← z.count i t]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p Rat.natCast_nonneg)
    (lower (z.counted i t) a v)

def Fork (t : z.u.T i) (a : Nat) :=
  a < S ∧ ∃ x ∈ live i h l b t, ∃ y ∈ live i h l b t,
    z.name i a t x = z.name i a t y ∧ z.name i (a+1) t x ≠ z.name i (a+1) t y

theorem activity {t : z.u.T i} {a : Nat} (u : Fork i h l b t a) :
    a ∈ (h.book i).slots t := by
  obtain ⟨m,x,hx,y,hy,e,f⟩ := u
  have sub := (alive_sub (h.cut l b) (z.tree i t) (z.rows i t)).subset
  apply active_mem.mpr
  exact ⟨m,(h.threshold i).split _ _ _ _ _ (sub hx) (sub hy) e f
    (heavy i h l b hx _) (heavy i h l b hy _)⟩

end Source.Cohort
end EH26.Laws
