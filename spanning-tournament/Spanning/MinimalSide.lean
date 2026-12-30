module

public import Spanning.Triangle

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- No nonempty source side can be carved out of the remaining vertices
after discarding x, even if the separator is moved. -/
def MinimalSide (T : Digraph n) (s : List (Fin n)) (X : Fin n → Prop) : Prop :=
  ∀ x, x ∉ s → X x → ∀ r : List (Fin n), r.Nodup → r.length ≤ s.length →
    ∀ A : Fin n → Prop, (∀ v, v ∉ r → A v → v ∉ s ∧ X v ∧ v ≠ x) →
    (∃ v, v ∉ r ∧ A v) → x ∉ r → Sep T r A → False

theorem MinimalSide.win (minimal : MinimalSide T s X) (t : Tournament T)
    (deg : ∀ v, k ≤ indeg T v) (hs : s.length < k) (ns : s.Nodup) (cut : Sep T s X)
    (x) (xs : x ∉ s) (ax : X x) : ∃ a, a ∉ s ∧ X a ∧ T x a := by
  obtain ⟨b,bs,ab,bx⟩ := side_previous t deg hs cut xs ax
  apply Classical.byContradiction
  intro no
  apply minimal x xs ax s ns (Nat.le_refl _) (fun v => X v ∧ v ≠ x)
    (fun _ h a => ⟨h,a⟩) ⟨b,bs,ab,fun e => t.1.1 x (e ▸ bx)⟩ xs
  intro u v us vs au nv
  by_cases eq : v = x
  · subst v
    exact (t.1.2 u x au.2).resolve_right fun e => no ⟨u,us,au.1,e⟩
  exact cut u v us vs au.1 (fun av => nv ⟨av,eq⟩)

/-- Shrinking the live source side while moving the separator cannot
reduce the number of opposite survivors. -/
theorem minimal_side (ns : s.Nodup) (hs : s.length < k) (cut : Sep T s X)
    (left : ∃ v, v ∉ s ∧ X v)
    (right : ∀ L : List (Fin n), L.length < k → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L) :
    ∃ r : List (Fin n), ∃ A : Fin n → Prop, r.Nodup ∧ r.length < k ∧ Sep T r A ∧
      (∃ v, v ∉ r ∧ A v) ∧
      (∀ L : List (Fin n), L.length < k → ∃ v, v ∉ r ∧ ¬ A v ∧ v ∉ L) ∧ MinimalSide T r A := by
  let B := (List.finRange n).filter fun v => decide (v ∉ s ∧ X v)
  have mem (v) : v ∈ B ↔ v ∉ s ∧ X v := by simp [B,List.mem_finRange]
  have nb : B.Nodup := (List.nodup_finRange n).filter _
  have dis : (B ++ s).Nodup := List.nodup_append.mpr ⟨nb,ns,by
    intro a ha b hb eq
    subst b
    exact ((mem a).mp ha).1 hb⟩
  let Y := (List.finRange n).filter fun v => decide (v ∉ s ∧ ¬ X v)
  have ny : Y.Nodup := (List.nodup_finRange n).filter _
  have ym (v) : v ∈ Y ↔ v ∉ s ∧ ¬ X v := by simp [Y,List.mem_finRange]
  have ly : k ≤ Y.length := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨v,h,a,e⟩ := right Y lt
    exact e ((ym v).mpr ⟨h,a⟩)
  have all : (B ++ s ++ Y).Nodup := List.nodup_append.mpr ⟨dis,ny,by
    intro a ha b hb eq
    subst b
    exact (List.mem_append.mp ha).elim (fun e => ((ym a).mp hb).2 ((mem a).mp e).2)
      ((ym a).mp hb).1⟩
  have total := all.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
  simp only [List.length_append,List.length_finRange] at total
  suffices go : ∀ C : List (Fin n), ∀ r : List (Fin n), ∀ A : Fin n → Prop,
      C.length + r.length + k ≤ n → (∀ v, v ∉ r → A v → v ∈ C) →
      r.Nodup → r.length < k → Sep T r A → (∃ v, v ∉ r ∧ A v) →
      ∃ q : List (Fin n), ∃ U : Fin n → Prop, q.Nodup ∧ q.length < k ∧ Sep T q U ∧
        (∃ v, v ∉ q ∧ U v) ∧
        (∀ L : List (Fin n), L.length < k → ∃ v, v ∉ q ∧ ¬ U v ∧ v ∉ L) ∧ MinimalSide T q U by
    exact go B s X (by omega) (fun v h a => (mem v).mpr ⟨h,a⟩) ns hs cut left
  intro C
  generalize eq : C.length = j
  induction j using Nat.strongRecOn generalizing C with
  | ind j ih =>
    intro r A bound cover nr small sep live
    by_cases good : MinimalSide T r A
    · refine ⟨r,A,nr,small,sep,live,?_,good⟩
      intro L ll
      apply Classical.byContradiction
      intro no
      have sub : List.finRange n ⊆ C ++ r ++ L := by
        intro v _
        simp only [List.mem_append]
        by_cases vr : v ∈ r
        · exact .inl (.inr vr)
        by_cases av : A v
        · exact .inl (.inl (cover v vr av))
        exact .inr (Classical.byContradiction fun e => no ⟨v,vr,av,e⟩)
      have sz := (List.nodup_finRange n).length_le_of_subset sub
      simp only [List.length_append,List.length_finRange] at sz
      omega
    apply Classical.byContradiction
    intro fail
    apply good
    intro x xr ax q nq lq U sub ne _ newcut
    have xc := cover x xr ax
    have lt : (C.erase x).length < j := by
      rw [List.length_erase_of_mem xc]
      have := List.length_pos_of_mem xc
      omega
    apply fail
    apply ih _ lt _ rfl q U (by omega) _ nq (by omega) newcut ne
    intro v h a
    obtain ⟨vr,av,vx⟩ := sub v h a
    exact (List.mem_erase_of_ne vx).mpr (cover v vr av)

end Spanning
