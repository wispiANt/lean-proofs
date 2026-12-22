module

public import EH26.DenseLines

/-! Characterize the posterior at a slot end by its last ordinary
history, the retained register, and the selected band cells and draws. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
variable {X : Type} {k d : Nat} (s : Laws.Source X k d) (w : s.Sample)

def indices (i b : Nat) := s.prev i (one b) ++ if s.band i = b then [i] else []

theorem indices_sub {i : Nat} (hi : i ∈ s.times) (b : Nat) :
    (indices s i b).Sublist s.times := by
  have a := s.past_sub hi (one b)
  unfold indices
  split
  · exact a
  · rw [List.append_nil]
    exact (List.sublist_append_left ..).trans a

def visible (i b : Nat) (x : X) :=
  (s.hist i x,s.reg i x,(indices s i b).map fun j => s.cell j x)

theorem visible_kernel {i b : Nat} (hi : i ∈ s.times) {x y : X} (hx : Occurs s.L x)
    (hy : Occurs s.L y) (u : visible s i b y = visible s i b x) {j : Nat}
    (hj : j ∈ indices s i b) : s.m y j = s.m x j := by
  simp only [visible,Prod.mk.injEq,List.map_inj_left] at u
  rcases List.mem_append.mp hj with h|h
  · obtain ⟨v,r,_⟩ := s.prev_mem.mp h
    exact s.locality j v y hy x hx (s.refines j v i hi r y hy x hx u.1).1 (u.2.2 j hj)
  · split at h
    · have e := List.mem_singleton.mp h
      subst j
      exact s.locality i hi y hy x hx u.1 (u.2.2 i hj)
    contradiction

end EH26.Dense
