module

public import EH26.DenseSeparated

/-! The entire-tree probability of a line failure is at most the
fixed-line bound times a constant depending only on the retained
mass threshold, the slot count and the leaf cap. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Layout
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process
open Laws Laws.Source Geo.Words.Game.Marker EH25.Geo
open scoped Classical
variable {X P : Type} {k d K G Z : Nat} {s : Laws.Source X k d}
    {hz : 0 < Z} {l : Tape X k d K ((k-1)*Z)} {ρ : Rat} (L : Layout s P G hz l)
    (w : s.Sample) (bad : Grid X → Bool) (p : 0 < ρ)
    (ts : Nat → List (Test (Grid X))) (past : ∀ a < (k-1)*Z, Before w a (ts a))

include past in
theorem locate {T : Law (Grid X)} (h : L.line w bad p T = true) :
    ∃ a < (k-1)*Z, ∃ x, Occurs T x ∧ L.A.hit G (L.first w bad p) (ts a) a T x = true := by
  let q := L.first w bad p
  obtain ⟨z,i,t,rfl,n,e⟩ := of_decide_eq_true h
  apply Classical.byContradiction
  intro u
  have er : ∀ j ≤ z.last i q t, q.erase (z.rep i q t j) = false := by
    intro j hj
    have m := z.rep_mem i q t hj
    change 0 < (alive q _ _).length at n
    rw [Cohort.sample,reported,if_neg (Nat.ne_of_gt n),alive] at m
    split at m
    · contradiction
    simpa using (List.mem_filter.mp m).2
  have ok : L.A.Nonexceptional z i q t :=
    fun j hj _ ha => L.A.good (L.A.screened w bad l p (er _ hj)).1 ha
  exact e (L.A.clear z i q t G hz ts past ok er
    (fun a ha x hx hit => u ⟨a,ha,x,hx,hit⟩))

def contact (a : Nat) (T : Law (Grid X)) :=
  decide (∃ x, Occurs T x ∧ L.A.hit G (L.first w bad p) (ts a) a T x = true)

theorem at_slot (a : Nat) {b : Rat} (nn : 0 ≤ b) (before : Before w a (ts a))
    (test : L.A.Fixed (L.first w bad p) w (ts a) a b) :
    charge (trees w) (L.contact w bad p ts a) ≤ (Album.price k ((k-1)*Z):Rat)*b/ρ := by
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm,charge,← Law.scale]
  apply Rat.le_trans _ (L.A.estimate G (L.first w bad p) w (ts a) a nn before.1 test)
  apply mono
  intro T ht
  let q := L.first w bad p
  let f (x : Grid X) := flag (L.A.hit G q (ts a) a T x)
  by_cases e : L.contact w bad p ts a T = true
  · obtain ⟨x,⟨r,hx⟩,hit⟩ := of_decide_eq_true e
    obtain ⟨_,_,g⟩ := of_decide_eq_true hit
    have er : q.erase x = false := (of_decide_eq_true g).1
    have h : ρ ≤ r := q.retained_mass ht hx er
    have u : r*f x ≤ T.mean f := at_atom hx f (fun _ => flag_nonneg _)
    change ρ*flag (L.contact w bad p ts a T) ≤ T.mean f
    rw [show f x = 1 from if_pos hit,Rat.mul_one] at u
    rw [flag,if_pos e,Rat.mul_one]
    exact Rat.le_trans h u
  · rw [flag,if_neg e,Rat.mul_zero]
    conv => lhs; rw [← T.constant 0]
    exact mono T (fun _ _ => flag_nonneg _)

include past in
theorem lines {b : Rat} (nn : 0 ≤ b)
    (test : ∀ a < (k-1)*Z, L.A.Fixed (L.first w bad p) w (ts a) a b) :
    charge (trees w) (L.line w bad p) ≤
      (((k-1)*Z:Nat):Rat)*((Album.price k ((k-1)*Z):Rat)*b/ρ) := by
  have h := union_mean (trees w) (List.range ((k-1)*Z)) (L.contact w bad p ts) (L.line w bad p)
    (by
      intro _ _ hit
      obtain ⟨a,ha,x,hx,hh⟩ := L.locate w bad p ts past hit
      exact ⟨a,List.mem_range.mpr ha,decide_eq_true ⟨x,hx,hh⟩⟩)
    (fun _ => (Album.price k ((k-1)*Z):Rat)*b/ρ)
    (fun a ha => L.at_slot w bad p ts a nn (past _ (List.mem_range.mp ha))
      (test _ (List.mem_range.mp ha)))
  rw [total_const,List.length_range] at h
  exact h

end EH26.Dense.Layout
