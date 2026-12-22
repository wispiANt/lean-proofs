module

public import EH26.Array74
public import EH26.Solve80

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open Std Lean.Grind Linear Trajectory Describe60 Original74 Array74 Joint55
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open scoped Classical

/-! ### Rows which do not depend on the selection -/

section funs
variable {X G : Type} [IntModule G]

/-- Functions into a module, pointwise. -/
def funModule : IntModule (X → G) where
  zero := fun _ => 0
  add f g := fun x => f x + g x
  neg f := fun x => -f x
  sub f g := fun x => f x - g x
  nsmul := ⟨fun n f x => n • f x⟩
  zsmul := ⟨fun n f x => n • f x⟩
  add_zero f := funext fun x => AddCommMonoid.add_zero (f x)
  add_comm f g := funext fun x => AddCommMonoid.add_comm (f x) (g x)
  add_assoc f g h := funext fun x => AddCommMonoid.add_assoc (f x) (g x) (h x)
  neg_add_cancel f := funext fun x => AddCommGroup.neg_add_cancel (f x)
  sub_eq_add_neg f g := funext fun x => AddCommGroup.sub_eq_add_neg (f x) (g x)
  zero_zsmul f := funext fun x => IntModule.zero_zsmul (f x)
  one_zsmul f := funext fun x => IntModule.one_zsmul (f x)
  add_zsmul n m f := funext fun x => IntModule.add_zsmul n m (f x)
  zsmul_natCast_eq_nsmul n f := funext fun x => IntModule.zsmul_natCast_eq_nsmul n (f x)

attribute [local instance] funModule

theorem dot_apply (p : Row) (fs : List (X → G)) (x : X) :
    dot p fs x = dot p (fs.map fun f => f x) := by
  induction p generalizing fs with
  | nil => rfl
  | cons m p ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      rw [List.map_cons,dot,dot,← ih]
      rfl

/-- n entries which vary with x, as n functions. -/
def spread (n : Nat) (f : X → List G) : List (X → G) :=
  (List.range n).map fun r x => (f x)[r]?.getD 0

theorem spread_length (n : Nat) (f : X → List G) : (spread n f).length = n := by simp [spread]

theorem spread_apply {n : Nat} {f : X → List G} (x : X) (len : (f x).length = n) :
    (spread n f).map (fun g => g x) = f x := by
  apply List.ext_getElem
  · simp [spread,len]
  intro i h₁ h₂
  simp [spread,h₂]

def still (K : List G) : List (X → G) := K.map fun k _ => k

omit [IntModule G] in
theorem still_apply (K : List G) (x : X) : (still K).map (fun g => g x) = K := by
  simp [still,Function.comp_def]

/-- A projection of families of rows gives one row for all x. -/
theorem uniform_row {M : Type} [IntModule M] {big small : List (X → G)} {Y Y' : List M}
    (P : Project big Y small Y') (p : Row) :
    ∃ q : Row, (∀ x, dot q (big.map fun f => f x) = dot p (small.map fun f => f x)) ∧
      dot q Y = dot p Y' := by
  obtain ⟨q,h,k⟩ := P.2 p
  exact ⟨q,fun x => by rw [← dot_apply,← dot_apply,h],k⟩
end funs

/-! ### Cutting a list into named pieces -/

theorem cuts {J X : Type} (js : List J) (nd : js.Nodup) (n : J → Nat) (L : List X)
    (len : L.length = (js.map n).sum) :
    ∃ f : J → List X, (∀ j ∈ js, (f j).length = n j) ∧ js.flatMap f = L := by
  induction js generalizing L with
  | nil => exact ⟨fun _ => [],by simp,by simpa using (List.length_eq_zero_iff.mp len).symm⟩
  | cons j js ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons] at len
    obtain ⟨f,size,eq⟩ := ih nd (L.drop (n j)) (by rw [List.length_drop,len]; omega)
    refine ⟨fun i => if i = j then L.take (n j) else f i,?_,?_⟩
    · intro i hi
      by_cases e : i = j
      · subst i; simp; omega
      · simp only [e,if_false]
        exact size i ((List.mem_cons.mp hi).resolve_left e)
    · rw [List.flatMap_cons,if_pos rfl]
      have : (js.flatMap fun i => if i = j then L.take (n j) else f i) = js.flatMap f := by
        unfold List.flatMap
        refine congrArg _ (List.map_congr_left fun i hi => ?_)
        rw [if_neg]
        rintro rfl
        exact out hi
      rw [this,eq,List.take_append_drop]

/-- The columns of one stage on the original line. -/
structure Side (G : Type) where
  common : List G
  site : Index → List G
  n : Nat
  size : ∀ i, (site i).length = n

variable {G C J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] [DecidableEq C] {a : Nat}

/-- A menu given by its slots. -/
def slotted (E : List (Expr a)) (cs : List C) (f : C → List (Expr a)) : Menu C a :=
  ⟨E,cs.map fun b => (b,f b),[]⟩

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem slotted_slots (E : List (Expr a)) (cs : List C) (f : C → List (Expr a)) (b : C)
    (hb : b ∈ cs) : Truth67.slots (slotted E cs f) (some b) = f b := by
  induction cs with
  | nil => simp at hb
  | cons d cs ih =>
    by_cases e : d = b
    · subst d; simp [Truth67.slots,slotted]
    have t := ih ((List.mem_cons.mp hb).resolve_left (Ne.symm e))
    simpa [Truth67.slots,slotted,e] using t

/-- Every stage and its menu have equal row signs at one common selection. -/
def Signs (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d) (x : Matrix R k d)
    (h : R.Enum.Independent x l) (c : Index → C) (S : J → Side G) (m : J → Menu C a) : Prop :=
  ∀ (N : Nat) (ρ : Fin N → C) (tests : List (J × List (Fin N) × Row)),
    ∃ g : Fin N → Index, (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ ∧
      ∀ t ∈ tests, polarity (dot t.2.2 (formal o l x h (m t.1) N ρ t.2.1)) =
        polarity (dot t.2.2 ((S t.1).common ++ t.2.1.flatMap fun i => (S t.1).site (g i)))

/-- The size and position rules for the expressions of a menu. -/
structure Fits (m : Menu C a) (k n : Nat) : Prop where
  common : m.common.length = k
  sites : ∀ b, (Truth67.slots m (some b)).length = n
  fixed : ∀ e ∈ m.common, Original74.Fixed e
  own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e

end EH26.Frame.Free80
