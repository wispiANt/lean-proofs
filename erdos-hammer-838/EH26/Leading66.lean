module

public import EH26.Basis66
public import EH26.EnumBasis

@[expose] public section
noncomputable section
namespace EH26.Frame.Leading66
open Std Lean.Grind Linear Group54
open EH26.Sweep.Scalar.Field.Uni
open scoped Classical

variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {g : G}

local notation "rat" => R.rat

variable (hg : 0 < g)
include hg


/-! ## Rational independence in the format of the description data -/

section block
omit hg
omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
open R.Enum (combine)

theorem combine_congr (f : Nat → R) {u v : Nat → Rat} (n : Nat) (h : ∀ j, j < n → u j = v j) :
    combine f u n = combine f v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [combine]
    rw [ih fun j hj => h j (by omega),h n (by omega)]

theorem combine_zero (f : Nat → R) (n : Nat) : combine f (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [combine,ih]
    rw [show rat 0 = 0 from rfl]; grind

theorem combine_scale (f : Nat → R) (u : Nat → Rat) (D : Rat) (n : Nat) :
    combine f (fun j => u j * D) n = rat D * combine f u n := by
  induction n with
  | zero => show (0 : R) = rat D * 0; grind
  | succ n ih =>
    simp only [combine,ih]
    rw [← R.mul_rat]; grind

variable {k d : Nat}

/-- A single-row matrix whose first block is the list of leading
coefficients. This is the shape of the independent blocks in the
description data, so `EnumBasis.basis` applies. -/
def row (c : List R) : EH26.Sweep.Scalar.Matrix R 1 c.length := fun _ j => c.getD j.val 0
def diagonal (n : Nat) : R.Enum.Block 1 n := List.ofFn fun j : Fin n => ((0 : Fin 1),j)

theorem pick_row (c : List R) (j : Nat) (hj : j < c.length) :
    R.Enum.pick (row c) (diagonal c.length) 0 j = c.getD j 0 := by
  simp [R.Enum.pick,diagonal,row,hj]

/-! ### A common rational basis for finitely many leading coefficients

The paper asks for rational independence only within each symbol's
direction list. The soundness charts read every symbol of one
job in a single independent block. Both formats agree: express all
leading coefficients in one rational basis of their joint span. -/

def Indep (b : List R) : Prop :=
  ∀ u : Nat → Rat, combine (fun j => b.getD j 0) u b.length = 0 → ∀ j, j < b.length → u j = 0

def InSpan (b : List R) (x : R) : Prop :=
  ∃ u : Nat → Rat, x = combine (fun j => b.getD j 0) u b.length

theorem combine_congr_left {f f' : Nat → R} (u : Nat → Rat) (n : Nat) (h : ∀ j, j < n → f j = f' j) :
    combine f u n = combine f' u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [combine]
    rw [ih fun j hj => h j (by omega),h n (by omega)]

theorem snoc_get (b : List R) (x : R) (j : Nat) (hj : j < b.length) :
    (b ++ [x]).getD j 0 = b.getD j 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]

theorem snoc_last (b : List R) (x : R) : (b ++ [x]).getD b.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem combine_snoc (b : List R) (x : R) (u : Nat → Rat) :
    combine (fun j => (b ++ [x]).getD j 0) u (b ++ [x]).length =
      combine (fun j => b.getD j 0) u b.length + rat (u b.length) * x := by
  rw [List.length_append,List.length_singleton,combine,snoc_last,
    combine_congr_left _ _ (fun j hj => snoc_get b x j hj)]

theorem InSpan.snoc {b : List R} {y : R} (x : R) (h : InSpan b y) : InSpan (b ++ [x]) y := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨fun j => if j < b.length then u j else 0,?_⟩
  rw [combine_snoc,if_neg (Nat.lt_irrefl _),show rat 0 = 0 from rfl,
    combine_congr _ _ (v := u) (fun j hj => if_pos hj)]
  grind

theorem InSpan.last (b : List R) (x : R) : InSpan (b ++ [x]) x := by
  refine ⟨fun j => if j = b.length then 1 else 0,?_⟩
  rw [combine_snoc,if_pos rfl,combine_congr _ _ (v := fun _ => 0)
    (fun j hj => if_neg (Nat.ne_of_lt hj)),combine_zero,show rat 1 = 1 from rfl]
  grind

theorem Indep.snoc {b : List R} {x : R} (ind : Indep b) (out : ¬InSpan b x) : Indep (b ++ [x]) := by
  intro u h
  rw [combine_snoc] at h
  have un : u b.length = 0 := by
    apply Classical.byContradiction
    intro nz
    apply out
    refine ⟨fun j => u j * (-(1 / u b.length)),?_⟩
    rw [combine_scale]
    have k : rat (u b.length) * rat (1 / u b.length) = 1 := by
      rw [R.mul_rat,Rat.mul_comm,Rat.div_mul_cancel nz]; rfl
    have m : rat (-(1 / u b.length)) = -rat (1 / u b.length) := by
      have := R.add_rat (-(1 / u b.length)) (1 / u b.length)
      rw [Rat.neg_add_cancel,show rat 0 = 0 from rfl] at this
      grind
    rw [m]
    grind
  rw [un,show rat 0 = 0 from rfl] at h
  have h0 : combine (fun j => b.getD j 0) u b.length = 0 := by grind
  intro j hj
  rw [List.length_append,List.length_singleton] at hj
  rcases Nat.lt_or_ge j b.length with lt | ge
  · exact ind u h0 j lt
  · rw [show j = b.length by omega]; exact un

/-- Finitely many reals lie in the rational span of one independent list. -/
theorem common_basis (c : List R) : ∃ b : List R, Indep b ∧ ∀ x ∈ c, InSpan b x := by
  suffices ∀ (c : List R) (b : List R), Indep b →
      ∃ b' : List R, Indep b' ∧ (∀ y, InSpan b y → InSpan b' y) ∧ ∀ x ∈ c, InSpan b' x by
    obtain ⟨b,i,_,h⟩ := this c [] (fun _ _ j hj => False.elim (Nat.not_lt_zero _ hj))
    exact ⟨b,i,h⟩
  intro c
  induction c with
  | nil => exact fun b i => ⟨b,i,fun _ h => h,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x c ih =>
    intro b i
    by_cases m : InSpan b x
    · obtain ⟨b',i',mono,h⟩ := ih b i
      exact ⟨b',i',mono,List.forall_mem_cons.mpr ⟨mono x m,h⟩⟩
    · obtain ⟨b',i',mono,h⟩ := ih (b ++ [x]) (i.snoc m)
      exact ⟨b',i',fun y hy => mono y (hy.snoc x),
        List.forall_mem_cons.mpr ⟨mono x (InSpan.last b x),h⟩⟩

end block

end EH26.Frame.Leading66
