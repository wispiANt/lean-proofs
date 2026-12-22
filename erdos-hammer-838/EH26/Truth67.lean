module

public import EH26.Join66

/-! Restriction of a physical symbol order with a block of common labels
followed by one block at each site. A rank is a block number paired with
a label. Numbering is from low to high, while charts list keys high first.
The occurrence map fixes block zero and embeds every visited site. -/

@[expose] public section
namespace EH26.Frame.Truth67
open Std Lean.Grind Sweep.Flags Describe60 Truth64
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
variable {k d a n m : Nat}
abbrev Key (a : Nat) := Nat × Fin a

def keys (a n : Nat) : List (Key a) :=
  (List.range (n+1)).reverse.flatMap fun i => (List.finRange a).reverse.map (Prod.mk i)

def place (f : Fin n → Fin m) : Nat → Nat
  | 0 => 0
  | i+1 => if h : i < n then (f ⟨i,h⟩).val+1 else 0

def rankAt (f : Fin n → Fin m) (j : Key a) := place f j.1 * a + j.2.val

theorem ordered (a : Nat) (f : Fin n → Fin m) (inc : ∀ i j, i < j → f i < f j) :
    (keys a n).Pairwise fun i j => rankAt f j < rankAt f i := by
  have mono (i j : Nat) (hi : i ≤ n) (lt : j < i) : place f j < place f i := by
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => simp [place,show i < n by omega]
      | succ j =>
        have t := inc ⟨j,by omega⟩ ⟨i,by omega⟩ (show j < i by omega)
        simpa [place,show i < n by omega,show j < n by omega] using! t
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.pairwise_reverse.mpr
    apply List.pairwise_iff_getElem.mpr
    intro u v hu hv lt
    simp [rankAt,lt]
  · have up : (List.range (n+1)).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr (by intros; simpa))
    apply up.imp_of_mem
    intro i j hi hj lt x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    have z := Nat.mul_le_mul_right a (mono i j (by simpa [Nat.lt_succ_iff] using hi) lt)
    simp only [rankAt]
    rw [Nat.succ_mul] at z
    omega

theorem key_mem (i : Nat) (hi : i ≤ n) (j : Fin a) : (i,j) ∈ keys a n :=
  List.mem_flatMap.mpr ⟨i,by simp [Nat.lt_succ_iff,hi],List.mem_map.mpr ⟨j,by simp [Word53.listed],rfl⟩⟩

variable (l : Block k d) (x : Matrix R k d) (h : Independent x l)

def spike (j : Key a) (v : List Rat) : Column (J:=Key a) l :=
  fun t i => if t = j then v[i.val]?.getD 0 else 0

noncomputable def value (j : Nat) (v : List Rat) :=
  Formal.single j ((basis x l h).value (fun i => v[i.val]?.getD 0))

theorem one (r : Key a → Nat) (js : List (Key a))
    (ord : js.Pairwise fun i j => r j < r i) (j : Key a) (mem : j ∈ js) (v : List Rat) :
    (symbols (basis x l h) r js ord).value (spike l j v) = value l x h (r j) v := by
  let g := fun t => Formal.single (r t) ((basis x l h).value (spike l j v t))
  have off (t) (ne : t ≠ j) : g t = 0 := by
    have z := ((basis x l h).injective (spike l j v t)).mpr (by simp [spike,ne])
    simp [g,z]
  change aggregate js g = _
  have eq : g j = value l x h (r j) v := by
    have z : spike l j v j = fun i => v[i.val]?.getD 0 := by funext i; simp [spike]
    simp [g,z,value]
  rw [← eq]
  have none (ts : List (Key a)) (out : j ∉ ts) : aggregate ts g = 0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.mem_cons,_root_.not_or] at out
      change g t + aggregate ts g = _
      rw [off t (Ne.symm out.1),ih out.2,AddCommMonoid.zero_add]
  induction js with
  | nil => contradiction
  | cons t ts ih =>
    change g t + aggregate ts g = _
    obtain ⟨top,ord⟩ := List.pairwise_cons.mp ord
    by_cases e : t = j
    · subst t
      rw [none ts (fun m => Nat.lt_irrefl _ (top j m)),AddCommMonoid.add_zero]
    rw [off t e,AddCommMonoid.zero_add]
    exact ih ord ((List.mem_cons.mp mem).resolve_left (Ne.symm e))

inductive Expr (a : Nat) where
  | empty
  | common (label : Fin a) (v : List Rat)
  | role (index : Nat) (label : Fin a) (v : List Rat)
  | sum (p q : Expr a)

def column (is : List (Fin n)) : Expr a → Column (J:=Key a) l
  | .empty => zero _ _
  | .common j v => spike l (0,j) v
  | .role i j v => match is[i]? with
    | none => zero _ _
    | some u => spike l (u.val+1,j) v
  | .sum p q => add (column is p) (column is q)

end EH26.Frame.Truth67
