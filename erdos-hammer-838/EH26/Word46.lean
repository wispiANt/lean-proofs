module

public import EH26.Gap45
public import EH26.Pure46

/-! Two bounded subwords of the same word are represented by
their ordered union and two projections. The projections can overlap. -/

@[expose] public section
namespace EH26.Frame.Word46
open EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Gap45
variable {C F : Type} [Lean.Grind.Field F] [LT F]

theorem merge {α : Type} {xs ys zs : List α} (a : ys.Sublist xs) (b : zs.Sublist xs) :
    ∃ us, us.Sublist xs ∧ ys.Sublist us ∧ zs.Sublist us ∧ us.length ≤ ys.length + zs.length := by
  induction xs generalizing ys zs with
  | nil =>
    simp at a b
    subst ys zs
    exact ⟨[],.refl _,.refl _,.refl _,by simp⟩
  | cons x xs ih =>
    rcases List.sublist_cons_iff.mp a with l|⟨ys,rfl,l⟩ <;>
      rcases List.sublist_cons_iff.mp b with r|⟨zs,rfl,r⟩ <;>
      obtain ⟨us,s,u,v,h⟩ := ih l r
    · exact ⟨us,s.cons _,u,v,h⟩
    · exact ⟨x::us,s.cons_cons _,u.cons _,v.cons_cons _,by simp; omega⟩
    · exact ⟨x::us,s.cons_cons _,u.cons_cons _,v.cons _,by simp; omega⟩
    · exact ⟨x::us,s.cons_cons _,u.cons_cons _,v.cons_cons _,by simp; omega⟩

def rows {α : Type} (k : Nat) (xs : List α) :=
  (Checklist.choices xs).filter fun ys => decide (ys.length ≤ k)

theorem mem_rows {α : Type} {xs ys : List α} {k : Nat} :
    ys ∈ rows k xs ↔ ys.Sublist xs ∧ ys.length ≤ k := by
  simp [rows,Checklist.chosen]

def picks (n : Nat) := Checklist.choices (List.finRange n)

theorem codes {ys xs : List Index} (s : ys.Sublist xs) :
    ∃ is ∈ picks xs.length, ys = is.map (Data.lookup (xs:=xs) rfl) := by
  have e : (List.finRange xs.length).map (Data.lookup (xs:=xs) rfl) = xs := by
    apply List.ext_getElem <;> simp [Data.lookup]
  obtain ⟨is,h,m⟩ := List.sublist_map_iff.mp (show ys.Sublist
    ((List.finRange xs.length).map (Data.lookup (xs:=xs) rfl)) from e.symm ▸ s)
  exact ⟨is,Checklist.chosen.mpr h,m⟩

noncomputable def stack : List F → Env F → Env F
  | [],e => e
  | x::xs,e => Data.withOne x (stack xs e)

def liftN : Nat → Env Term → Env Term
  | 0,f => f
  | n+1,f => Subst.lift (liftN n f)

theorem lifts {g : Env Term} {e f : Env F} (h : Subst.Realizes g e f) (vs : List F) :
    Subst.Realizes (liftN vs.length g) (stack vs e) (stack vs f) := by
  induction vs with
  | nil => exact h
  | cons x xs ih => exact Subst.extend_ok ih (k:=1) (d:=1) (fun _ _ => x)

noncomputable def around (d : Data C F) (vs : List F) (xs : List Index) :=
  stack vs (d.ctx ⟨[],[]⟩ xs)

def bothAt {n : Nat} (m : Nat) (is js : List (Fin n)) :=
  Pure46.pair (liftN m (Data.pull is false)) (liftN m (Data.pull js false))

theorem both_ok (d : Data C F) (vs : List F) (xs : List Index) (is js : List (Fin xs.length)) :
    Subst.Realizes (bothAt vs.length is js) (around d vs xs)
      (Pure46.pair (around d vs (is.map (Data.lookup (xs:=xs) rfl)))
        (around d vs (js.map (Data.lookup (xs:=xs) rfl)))) := by
  intro l i j
  simp only [bothAt,Pure46.pair]
  split
  · exact lifts (d.pull_ok rfl ⟨[],[]⟩ is false) vs _ _ _
  · exact lifts (d.pull_ok rfl ⟨[],[]⟩ js false) vs _ _ _

def expand (k m : Nat) (ps : List Sentence) : List Sentence :=
  (List.range (k+1)).flatMap fun n =>
    (picks n).flatMap fun is => (picks n).flatMap fun js =>
      ps.map (Subst.apply (bothAt m is js))

def Agree (d : Data C F) (xs : List Index) (k : Nat) (ps : List Sentence) (v w : List F) :=
  ∀ ys ∈ rows k xs, ∀ p ∈ ps,
    p.holds (ops F) (around d v ys) ↔ p.holds (ops F) (around d w ys)

variable {d : Data C F} {xs : List Index} {k m : Nat} {ps : List Sentence} {v w : List F}

theorem pairs (lv : v.length = m) (lw : w.length = m)
    (h : Agree d xs (k+k) (expand (k+k) m ps) v w)
    (ys : List Index) (hy : ys ∈ rows k xs) (zs : List Index) (hz : zs ∈ rows k xs)
    (p : Sentence) (hp : p ∈ ps) :
    p.holds (ops F) (Pure46.pair (around d v ys) (around d v zs)) ↔
    p.holds (ops F) (Pure46.pair (around d w ys) (around d w zs)) := by
  obtain ⟨y,ly⟩ := mem_rows.mp hy
  obtain ⟨z,lz⟩ := mem_rows.mp hz
  obtain ⟨us,s,u,t,b⟩ := merge y z
  have bound : us.length ≤ k+k := by omega
  obtain ⟨is,hi,rfl⟩ := codes u
  obtain ⟨js,hj,rfl⟩ := codes t
  have e := Subst.holds (both_ok d v us is js) p
  have f := Subst.holds (both_ok d w us is js) p
  rw [lv] at e
  rw [lw] at f
  exact e.symm.trans ((h us (mem_rows.mpr ⟨s,bound⟩) _ (List.mem_flatMap.mpr
    ⟨us.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨is,hi,List.mem_flatMap.mpr ⟨js,hj,List.mem_map.mpr ⟨p,hp,rfl⟩⟩⟩⟩)).trans f)

def lower : Nat → Nat → List Sentence → List Sentence
  | 0,_,ps => ps
  | n+1,k,ps => lower n (k+k) (expand (k+k) (n+1) (Pure46.project ps))

def width : Nat → Nat → Nat
  | 0,k => k
  | n+1,k => width n (k+k)

variable [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem iterate (iv : P.IVT F) {x y : F}
    (h : Agree d xs (width m k) (lower m k ps) [x] [y])
    (v : List F) (len : v.length = m) :
    ∃ w : List F, w.length = m ∧ Agree d xs k ps (v ++ [x]) (w ++ [y]) := by
  induction m generalizing k ps v with
  | zero =>
    simp at len
    subst v
    exact ⟨[],rfl,h⟩
  | succ m ih =>
    cases v with
    | nil => simp at len
    | cons a v =>
      have l : v.length = m := Nat.succ.inj len
      obtain ⟨w,r,hw⟩ := ih (k:=k+k) (ps:=expand (k+k) (m+1) (Pure46.project ps)) h v l
      obtain ⟨b,hb⟩ := Pure46.transfer iv ps (rows k xs) (around d (v++[x])) (around d (w++[y]))
        (pairs (by simp [l]) (by simp [r]) hw) a
      exact ⟨b::w,by simp [r],hb⟩

end EH26.Frame.Word46
