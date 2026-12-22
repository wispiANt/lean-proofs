module

public import EH26.PruningExterior

/-! Identify a row witnessing each actual first separation in a slot.
The two labels have the same ordinary history before the row, and
are already in different branches after its split. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Early
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
open scoped Classical
variable {X : Type} {k d i a m : Nat} {s : Laws.Source X k d} {w : s.Sample}

private theorem locate (D : Script X) {x y : X} (hx : x ∈ D.xs) (hy : y ∈ D.xs)
    {js : List Nat} (z : Divides (D.run js) x y) :
    ∃ i ∈ js, D.key i y = D.key i x ∧ D.cell i x < D.cell i y := by
  induction js with
  | nil =>
    obtain ⟨pre,t,rest,e,_⟩ := z
    simp [Script.run] at e
  | cons i js ih =>
    rw [Script.run,List.flatMap_cons] at z
    rcases divides_append z with g|⟨_,g⟩
    · rcases divides_append g with a|⟨a,b⟩
      · exact False.elim (Bool.false_ne_true (ordered a).1)
      exact ⟨i,List.mem_cons_self,((reads _ _ _ hx hy).mp a),(ordered b).2⟩
    obtain ⟨j,hj,h⟩ := ih g
    exact ⟨j,List.mem_cons_of_mem _ hj,h⟩

theorem differs {x y : Grid X} (hx : x ∈ (s.mixed w).ys) (hy : y ∈ (s.mixed w).ys)
    (hit : Divides (s.mid w a) x y) :
    ∃ i ∈ s.inst a, s.hist i x.1.1 = s.hist i y.1.1 ∧
      s.cell i x.1.1 ≠ s.cell i y.1.1 ∧ Process.agrees (pre s w i) x y ≠ true := by
  obtain ⟨i,hi,key,cell⟩ := locate (s.fresh w) hx hy hit
  have sep : Process.agrees (pre s w i) x y ≠ true := by
    rw [pre,List.range_succ,Script.pre_append]
    intro eq
    simp only [Script.run,List.flatMap_cons,List.flatMap_nil,List.append_nil,Script.step] at eq
    rw [agree_append,agree_append,Script.split,reads (s.fresh w).xs true ((s.fresh w).cell i) hx hy] at eq
    exact Nat.ne_of_lt cell eq.2.2.symm
  obtain ⟨b,u⟩ := (s.names w (s.mixed w) true i hy hx).mp key
  change y.2 = x.2 at b
  change s.answer i x.2 x.1 < s.answer i y.2 y.1 at cell
  rw [b] at cell
  have v := ((s.record_eq w true i x.2 ((s.mixed w).valid y hy).1
    ((s.mixed w).valid x hx).1).mp u).2.1
  refine ⟨i,hi,v.symm,?_,sep⟩
  unfold answer at cell
  split at cell
  · exact Nat.ne_of_lt cell
  omega

theorem branch (clock : s.slots = List.range m) {T : Law (Grid X)}
    (ht : Occurs (Layout.trees w) T) {x y : Grid X} (hx : Occurs T x) (hy : Occurs T y)
    (fork : separates s w m x y a) :
    ∃ i ∈ s.inst a, s.hist i x.1.1 = s.hist i y.1.1 ∧
      s.cell i x.1.1 ≠ s.cell i y.1.1 ∧ Process.agrees (pre s w i) x y ≠ true := by
  obtain ⟨ha,b,e⟩ := fork
  have d := ordered_leaves (ts:=s.questions w (s.mixed w) true) (s.mixed w).pos ht
  have t (z : Grid X) (hz : Occurs T z) : z ∈ T.atoms.map Prod.fst := by
    obtain ⟨r,hr⟩ := hz
    exact List.mem_map.mpr ⟨_,hr,rfl⟩
  have g {x y : Grid X} (hx : Occurs T x) (hy : Occurs T y)
      (eq : Process.agrees (s.pre w a) x y = true)
      (ne : Process.agrees (s.pre w (a+1)) x y ≠ true)
      (sep : Divides (s.questions w (s.mixed w) true) x y) :
      Divides (s.mid w a) x y := by
    obtain ⟨rest,f⟩ := Cohort.pre_part (w:=w) clock _ ha
    rw [f] at sep
    rcases divides_append sep with q|⟨q,_⟩
    · rw [Source.advance clock a ha] at q
      rcases divides_append q with h|⟨_,h⟩
      · exact False.elim (distinct h eq)
      exact h
    exact False.elim (ne q)
  rcases compare d (t x hx) (t y hy) with rfl|u|u
  · simp [Process.agrees] at e
  · exact differs (support ht hx) (support ht hy) (g hx hy (rev b) (fun q => e (rev q)) u)
  obtain ⟨i,hi,q,r,h⟩ := differs (support ht hy) (support ht hx) (g hy hx b e u)
  exact ⟨i,hi,q.symm,Ne.symm r,fun v => h (rev v)⟩

theorem end_of_mem (e : s.times = List.range m) (hi : i ∈ s.times) : End s i := by
  rw [e] at hi
  have u := List.mem_range.mp hi
  refine ⟨List.range' (i+1) (m-(i+1)),?_⟩
  rw [e]
  change _ = List.range i ++ ([i] ++ List.range' (i+1) (m-(i+1)))
  rw [← List.append_assoc,← List.range_succ,List.range_eq_range',List.range_eq_range']
  have t := List.range'_append_1 (s:=0) (m:=i+1) (n:=m-(i+1))
  rw [Nat.zero_add,Nat.add_sub_of_le u] at t
  exact t.symm

theorem part (w : s.Sample) (e : End s i) :
    ∃ us, s.questions w (s.mixed w) true = pre s w i ++ us := by
  obtain ⟨js,u⟩ := e
  refine ⟨(s.fresh w).run js,?_⟩
  change (s.fresh w).pre s.times = _
  rw [u,pre,List.range_succ,Script.pre_append]
  simp [Script.pre_append,Script.run]

end EH26.Dense.Early
