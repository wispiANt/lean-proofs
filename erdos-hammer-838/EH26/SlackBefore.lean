module

public import EH26.SlackPrefix

/-! Dropping the final padded instant cannot undo a branch split. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Early
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
open scoped Classical
variable {X : Type} {k d a i : Nat} {s : Laws.Source X k d}

theorem compare {x y : X} {xs : List X} {R : X → X → Prop}
    (h : xs.Pairwise R) (u : x ∈ xs) (v : y ∈ xs) : x = y ∨ R x y ∨ R y x := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp u with rfl|b <;> rcases List.mem_cons.mp v with rfl|c
    · exact .inl rfl
    · exact .inr (.inl (p _ c))
    · exact .inr (.inr (p _ b))
    exact ih q b c

theorem quiet (D : Script X) {x y : X} {is : List Nat}
    (h : ∀ j ∈ is, D.cell j x = D.cell j y) : ¬Divides (D.run is) x y := by
  intro m
  induction is with
  | nil => obtain ⟨_,_,_,e,_⟩ := m; simp [Script.run] at e
  | cons i is ih =>
    rw [Script.run,List.flatMap_cons] at m
    rcases divides_append m with e|⟨_,e⟩
    · rcases divides_append e with u|⟨_,v⟩
      · exact Bool.false_ne_true (Laws.ordered u).1
      exact Nat.ne_of_lt (Laws.ordered v).2 (h i List.mem_cons_self)
    exact ih (fun _ hj => h _ (List.mem_cons_of_mem i hj)) e

theorem rev {ts : List (Test X)} {x y : X} (h : Process.agrees ts x y = true) :
    Process.agrees ts y x = true := by
  simp [Process.agrees] at h ⊢
  intro t ht
  exact (h t ht).symm

theorem before {N : Nat} (w : s.Sample) (hours : s.slots = List.range N) (ha : a < N)
    (js : List Nat) (e : s.earlier (a+1) = List.range (i+1) ++ js)
    (pad : ∀ j ∈ js, ∀ x ∈ (s.mixed w).ys, (s.fresh w).cell j x = 0) :
    Before w a (pre s w i) := by
  obtain ⟨r,f⟩ := Cohort.pre_part (w:=w) hours _ ha
  have u : s.pre w (a+1) = pre s w i ++ (s.fresh w).run js := by
    rw [Source.pre,e,Script.pre_append]; rfl
  rw [u] at f
  refine ⟨⟨_,by rw [f,List.append_assoc]⟩,?_⟩
  intro T ht x hx y hy eq
  have h := ordered_leaves (ts:=s.questions w (s.mixed w) true) (s.mixed w).pos ht
  have t (z : Grid X) (hz : Occurs T z) : z ∈ T.atoms.map Prod.fst := by
    obtain ⟨b,hb⟩ := hz
    exact List.mem_map.mpr ⟨_,hb,rfl⟩
  have g {x y : Grid X} (hx : Occurs T x) (hy : Occurs T y)
      (b : Process.agrees (pre s w i) x y = true)
      (l : Divides (s.questions w (s.mixed w) true) x y) :
      Process.agrees (s.pre w (a+1)) x y = true := by
    rw [f] at l
    rw [u]
    rcases divides_append l with v|⟨v,_⟩
    · rcases divides_append v with q|⟨_,q⟩
      · exact False.elim (distinct q b)
      exact False.elim (quiet (s.fresh w) (fun j hj =>
        (pad j hj x (support ht hx)).trans (pad j hj y (support ht hy)).symm) q)
    exact v
  rcases compare h (t x hx) (t y hy) with rfl|l|l
  · simp [Process.agrees]
  · exact g hx hy eq l
  exact rev (g hy hx (rev eq) l)

end EH26.Dense.Early
