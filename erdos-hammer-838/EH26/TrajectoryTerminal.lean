module

public import EH26.TrajectoryOutput

/-! Unary and increasing-pair checks are equivalent to the played
terminal condition after the final deterministic witness pass. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree.Board
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}
  (d : Board a L) (t : Table A D U) (n : Nat) (r : Nat → L) (v : Nat → Tape F)

theorem checked :
    terminal (d.Test t) (List.range n) r v ↔
    (∀ i < n, (d.single t (r i)).holds (ops F) (read [v i])) ∧
    (∀ i j, i < j → j < n → (d.pair t (r i) (r j)).holds (ops F) (read [v i,v j])) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have s : [i].Sublist (List.range n) :=
        List.singleton_sublist.mpr (List.mem_range.mpr hi)
      exact h _ (s.map _) _ (.one _)
    intro i j ij hj
    have s : [i,j].Sublist (List.range n) := by
      apply embed (by simp [Increasing,ij]) List.pairwise_lt_range
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp <;> omega
    exact h _ (s.map _) _ (.two _ _)
  · rintro ⟨u,b⟩ xs s q h
    obtain ⟨is,k,rfl⟩ := List.sublist_map_iff.mp s
    have e : (is.map (logged r v)).map Prod.fst = is.map r := by rw [List.map_map]; rfl
    rw [e] at h
    generalize w : is.map r = labels at h
    cases h with
    | one x =>
      obtain ⟨i,z,rfl,rfl,hz⟩ := List.map_eq_cons_iff.mp w
      have m : z = [] := by simpa using hz
      subst z
      exact u i (List.mem_range.mp (List.singleton_sublist.mp k))
    | two x y =>
      obtain ⟨i,z,rfl,rfl,hz⟩ := List.map_eq_cons_iff.mp w
      obtain ⟨j,z,rfl,rfl,hz⟩ := List.map_eq_cons_iff.mp hz
      have m : z = [] := by simpa using hz
      subst z
      exact b i j (List.pairwise_lt_range.forall_sublist k)
        (List.mem_range.mp (k.subset (by simp)))

theorem final_word :
    p.tests.goal n (expand t) (d.codes r) (d.states r v) →
    ∃ z : Nat → Vec F d.last.width,
      terminal (d.Test t) (List.range n) r (fun i => push (pad (z i)) (v i)) := by
  rintro ⟨w,y,g,h⟩
  obtain ⟨x,rfl⟩ := a.common.onto w
  obtain ⟨f,e⟩ := Classical.axiomOfChoice fun i => a.privateVal.onto (y i)
  refine ⟨fun i => d.write x (f i),(d.checked t n _ _).mpr ⟨?_,?_⟩⟩
  · intro i hi
    have k := g i hi
    rw [single_code] at k
    rw [d.single_iff,shared,individual,(d.written ..).1,(d.written ..).2,e]
    exact k
  · intro i j ij hj
    have k := h i j ij hj
    rw [pair_code t ij] at k
    rw [d.pair_iff,shared,individual,individual,(d.written ..).1,(d.written ..).1,
      (d.written ..).2,(d.written ..).2,e,e]
    exact ⟨rfl,k⟩

theorem decode_word
    (h : terminal (d.Test t) (List.range n) r v) :
    p.tests.goal n (expand t) (d.codes r) (d.states r (fun i => tail (v i))) := by
  obtain ⟨u,b⟩ := (d.checked t n _ _).mp h
  have same (i : Nat) (hi : i < n) : shared a (v 0) = shared a (v i) := by
    cases i with
    | zero => rfl
    | succ i =>
      exact congrArg a.common.unpack ((d.pair_iff ..).mp (b 0 _ (Nat.succ_pos _) hi)).1
  refine ⟨shared a (v 0),fun i => individual a (v i),?_,?_⟩
  · intro i hi
    rw [single_code,same i hi]
    exact (d.single_iff ..).mp (u i hi)
  · intro i j ij hj
    rw [pair_code t ij,same i (Nat.lt_trans ij hj)]
    exact ((d.pair_iff ..).mp (b i j ij hj)).2

end EH26.Trajectory.VisitTree.Board
