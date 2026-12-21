module

public import EH25.SweepArity

@[expose] public section

/-! Definition 1.3 and the finite thinning argument, independent of the field.
List.Sublist selects occurrences in order. Equal entries can occur more than once. -/
namespace BM
variable {X I : Type} (arity : I → Nat) (test : I → List X → Prop)

def Everywhere (i : I) (xs : List X) : Prop :=
  ∀ t : List X, t.Sublist xs → t.length = arity i → test i t

def Forces (family : List I) (n N : Nat) : Prop :=
  ∀ xs : List X, xs.length = N →
    ∃ ys : List X, ys.Sublist xs ∧ ys.length = n ∧
      ∃ i ∈ family, Everywhere arity test i ys

def ES (family : List I) : Prop := ∀ n, ∃ N, Forces arity test family n N

def Avoids (family : List I) (xs : List X) : Prop :=
  ∀ i ∈ family, Everywhere arity (fun j t => ¬ test j t) i xs

def Sweep (family : List I) (m : Nat) : Prop :=
  ∃ xs : List X, xs.length = m ∧ Avoids arity test family xs

def width : List I → Nat
  | [] => 0
  | i::is => max (arity i) (width is)

theorem le_width {i : I} {is : List I} (h : i ∈ is) : arity i ≤ width arity is := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [width]
    rcases List.mem_cons.mp h with rfl | hj
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hj) (Nat.le_max_right _ _)

def bound (family : List I) (m n : Nat) :=
  EH25.SweepOnline.multiNeed 2 arity (max m n) family

theorem force_of_block {family : List I} {m : Nat}
    (h : ¬ Sweep arity test family m) (n : Nat) :
    Forces arity test family n (bound arity family m n) := by
  classical
  intro xs hx
  obtain ⟨zs, sub, len, mono⟩ := EH25.SweepOnline.all_arities [true,false]
    (by intro c; cases c <;> simp) arity (max m n) family
    (fun i t => decide (test i t)) xs (by rw [hx]; exact Nat.le_refl _)
  refine ⟨zs.take n,(List.take_sublist _ _).trans sub,by simp [Nat.min_eq_left (show n ≤ zs.length by omega)],?_⟩
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨zs.take m,by simp [Nat.min_eq_left (show m ≤ zs.length by omega)],?_⟩
  intro i hi t ht lt yes
  obtain ⟨c,hc⟩ := mono i hi
  have ct := hc t (ht.trans (List.take_sublist _ _)) lt
  apply no
  refine ⟨i,hi,?_⟩
  intro u hu lu
  have eq := (hc u (hu.trans (List.take_sublist _ _)) lu).trans ct.symm
  simpa [yes] using eq

theorem block_of_force {family : List I} {N : Nat}
    (h : Forces arity test family (width arity family) N) :
    ¬ Sweep arity test family N := by
  rintro ⟨xs,hx,a⟩
  obtain ⟨ys,sub,len,i,hi,ev⟩ := h xs hx
  have l : (ys.take (arity i)).length = arity i := by
    rw [List.length_take,len,Nat.min_eq_left (le_width arity hi)]
  exact a i hi _ ((List.take_sublist _ _).trans sub) l (ev _ (List.take_sublist _ _) l)

theorem es_iff (family : List I) :
    ES arity test family ↔ ∃ m, ¬ Sweep arity test family m := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := h (width arity family)
    exact ⟨N,block_of_force arity test hN⟩
  · rintro ⟨m,h⟩ n
    exact ⟨_,force_of_block arity test h n⟩

theorem failure_iff (family : List I) :
    ¬ ES arity test family ↔ ∀ m, Sweep arity test family m := by
  simp [es_iff]
end BM
