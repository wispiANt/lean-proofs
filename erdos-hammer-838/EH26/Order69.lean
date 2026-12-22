module

public import EH26.Answer68

/-! Order table for the physical site-major menu. Copies of a common
label are all below all repeated labels. Their dummy ranks are retained
only for the total-order check. -/

@[expose] public section
namespace EH26.Frame.Order69
open Std Erdos838.Group Sweep Sweep.Flags Pass62 Answer68 Describe60
variable {a n c r : Nat} {I D : Type}

abbrev Label (a : Nat) := Fin a ⊕ Fin a

def higher (back : Bool) (i j : Fin a) (o : Ordering) : Bool :=
  match o with
  | .lt => back
  | .gt => !back
  | .eq => decide (j.val < i.val)

def order (back : Bool) : Pivot.OrderTable (Label a) := fun _ x y o =>
  match x,y with
  | .inl i,.inl j => higher false i j o
  | .inr i,.inr j => higher back i j o
  | .inr _,.inl _ => true
  | .inl _,.inr _ => false

def score (back : Bool) (n : Nat) : Label a × Nat → Nat × Nat
  | (.inl j,i) => (i,j.val)
  | (.inr j,i) => (n + pos back n i,j.val)

def above (x y : Nat × Nat) := y.1 < x.1 ∨ (x.1 = y.1 ∧ y.2 < x.2)

variable (back : Bool) (d : Directions I)

theorem beats {x y : Label a × Nat} (hx : x.2 < n) (hy : y.2 < n) (s : Bool) :
    (Pivot.reader d (order back)).beats s x y = true ↔
      above (score back n x) (score back n y) := by
  obtain ⟨u,i⟩ := x
  obtain ⟨v,j⟩ := y
  change i < n at hx
  change j < n at hy
  cases u <;> cases v <;> cases back <;>
    simp only [Reading.beats,Pivot.reader,order,score,above,pos,rel,Bool.false_eq_true,if_false,if_true] <;>
    (try split) <;> (try split) <;> simp [higher] <;> omega

theorem score_inj {x y : Label a × Nat} (hx : x.2 < n) (hy : y.2 < n)
    (eq : score back n x = score back n y) : x = y := by
  obtain ⟨u,i⟩ := x
  obtain ⟨v,j⟩ := y
  change i < n at hx
  change j < n at hy
  cases u <;> cases v <;> cases back <;>
    simp [score,pos,Fin.ext_iff] at eq ⊢ <;> omega

theorem checks (n : Nat) : OrderChecks (Pivot.reader d (order (a:=a) back)) n := by
  constructor
  · intro s x hx
    rw [← Bool.not_eq_true,beats back d hx hx]
    simp [above]
  · intro s x y hx hy
    rw [beats back d hx hy,beats back d hy hx]
    by_cases e : score back n x = score back n y
    · exact .inr (.inl (score_inj back hx hy e))
    have neq : (score back n x).1 ≠ (score back n y).1 ∨ (score back n x).2 ≠ (score back n y).2 :=
      Classical.byContradiction fun h => e (Prod.ext (by grind) (by grind))
    unfold above
    omega
  · intro s x y z hx hy hz
    rw [beats back d hx hy,beats back d hy hz,beats back d hx hz]
    unfold above
    omega

/-- If the second list is strictly sorted and the first has no backward
pairs, then nodup and equal membership identify the two lists. -/
theorem identify {X : Type} (R : X → X → Prop) (xs ys : List X)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) (nd : xs.Nodup)
    (left : xs.Pairwise fun x y => ¬R y x)
    (right : ys.Pairwise fun x y => R x y)
    (irr : ∀ x, ¬ R x x) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((same x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨lx,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨ry,rs⟩ := List.pairwise_cons.mp right
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      have eq : x = y := by
        apply Classical.byContradiction; intro ne
        have hx := (List.mem_cons.mp ((same x).mp List.mem_cons_self)).resolve_left ne
        have hy := (List.mem_cons.mp ((same y).mpr List.mem_cons_self)).resolve_left (Ne.symm ne)
        exact lx y hy (ry x hx)
      subst y
      apply congrArg (x :: ·)
      apply ih ys _ tail ls rs
      intro z
      by_cases e : z = x
      · subst z
        exact iff_of_false out (fun h => irr _ (ry x h))
      simpa [e] using same z

local notation "K" => keysFor back a n

theorem in_range (j : Truth67.Key a) (h : j ∈ Truth67.keys a n) : j.1 ≤ n := by
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  simpa [Nat.lt_succ_iff] using hi

variable (labels : Enum (Label a))

theorem left_mem (p : Nat) (s : Bool) (x : Bool × Label a × Nat) :
    x ∈ (Pivot.names d (order back) labels n s).filter ((K).keep p s) ↔
      x.1 = s ∧ x.2.2 < n ∧ (K).keep p s x = true := by
  rw [List.mem_filter,← and_assoc]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,y.2.isLt⟩
  · rintro ⟨rfl,lt⟩
    exact List.mem_map.mpr ⟨(x.2.1,⟨x.2.2,lt⟩),Pivot.all_names ..,rfl⟩

theorem name_mem (p : Nat) (hp : p < n) (s : Bool) (x : Bool × Label a × Nat) :
    x ∈ (Pivot.names d (order back) labels n s).filter ((K).keep p s) ↔
      x ∈ (K).list.map ((K).name p s) := by
  rw [left_mem,List.mem_map]
  constructor
  · rcases x with ⟨s',u,i⟩
    rintro ⟨rfl,hi,keep⟩
    cases u with
    | inl j =>
      change (i == p) = true at keep
      obtain rfl := beq_iff_eq.mp keep
      exact ⟨(0,j),Truth67.key_mem _ (Nat.zero_le n) _,rfl⟩
    | inr j =>
      exact ⟨(pos back n i + 1,j),Truth67.key_mem _ (Chain68.pos_lt back hi) _,
        name_site back i hi _ _ _⟩
  · rintro ⟨⟨i,j⟩,mem,rfl⟩
    have hi : i ≤ n := in_range _ mem
    cases i with
    | zero => simp [keysFor,Slots68.keys,hp]
    | succ i =>
      have lt : i < n := hi
      simp [keysFor,Slots68.keys,lt,Chain68.pos_lt back lt]

variable [DecidableEq D] (m : Pivot57.Menu c r D (Label a) I)
open scoped Pivot

omit [DecidableEq D] in
theorem unsupported
    (z : ∀ u s j k i, k < m.arity u → m.entry u s (.inl j) k i = 0)
    (w : Word c) (u : D) (f : Nat → Nat) (s : Bool) (j : Fin a) (k : Nat) (ne : w.p ≠ k) :
    Pivot.column m.table w (.atom (u,1) f) (s,.inl j,k) = 0 := by
  simp only [Pivot.column,coeff,Expr.read,Pivot.weighted,Pivot57.Menu.table]
  suffices ∀ n, n ≤ m.arity u →
    Expr.part (Pivot.weighted m.table) w.p s (.inl j) (Expr.single k) (u,1) f n = 0 from
      this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro _
    simp [Expr.part,Expr.gate,Expr.single,ne]
  | succ n ih =>
    intro hn
    have eq : (Pivot.weighted m.table).entry (u,1) s (.inl j) n = 0 := by
      funext i
      change (1:Rat) * m.entry u s (.inl j) n i = 0
      rw [z u s j n i hn,Rat.mul_zero]
    rw [Expr.part,ih (by omega),eq]
    funext i
    simp [Expr.gate]
    exact Rat.zero_add _

end EH26.Frame.Order69
