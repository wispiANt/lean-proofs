module

public import EH26.Pivot58Symbols

/-! Finite formal sums indexed by an arbitrary linear
order, compared at the largest index where coefficients differ. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Describe60
open Std Lean.Grind Sweep.Flags
open scoped Classical

structure Formal (J K : Type) [IntModule K] where
  coeff : J → K
  finite : ∃ xs : List J, ∀ j, j ∉ xs → coeff j = 0

namespace Formal
variable {J K : Type} [IntModule K]

@[ext] theorem ext {x y : Formal J K} (h : ∀ j, x.coeff j = y.coeff j) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (Formal J K) := ⟨⟨fun _ => 0,[],by simp⟩⟩
instance : Add (Formal J K) where
  add x y := ⟨fun i => x.coeff i + y.coeff i,by
    obtain ⟨xs,h⟩ := x.finite
    obtain ⟨ys,k⟩ := y.finite
    refine ⟨xs ++ ys,fun i hi => ?_⟩
    simp at hi
    simp only [h i hi.1,k i hi.2,AddCommMonoid.zero_add]⟩

instance : Neg (Formal J K) where
  neg x := ⟨fun i => -x.coeff i,by
    obtain ⟨xs,h⟩ := x.finite
    exact ⟨xs,fun i hi => by simp only [h i hi]; grind⟩⟩

instance : Sub (Formal J K) := ⟨fun x y => x + -y⟩

instance : AddCommGroup (Formal J K) where
  add_zero _ := ext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := ext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := ext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := ext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := rfl

instance : IntModule (Formal J K) := Repeat.asModule _

@[simp] theorem coeff_zero (i : J) : (0 : Formal J K).coeff i = 0 := rfl
@[simp] theorem coeff_add (x y : Formal J K) (i : J) :
    (x + y).coeff i = x.coeff i + y.coeff i := rfl
@[simp] theorem coeff_neg (x : Formal J K) (i : J) : (-x).coeff i = -x.coeff i := rfl

@[simp] theorem coeff_scale (x : Formal J K) (i : J) (n : Nat) :
    (n • x).coeff i = n • x.coeff i := by
  induction n with
  | zero => simp [NatModule.zero_nsmul]
  | succ n ih => rw [NatModule.add_one_nsmul,coeff_add,ih,NatModule.add_one_nsmul]

theorem divisible (d : Linear.Divisible K) : Linear.Divisible (Formal J K) := by
  intro n x
  obtain ⟨xs,h⟩ := x.finite
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice fun i => d n (x.coeff i)
  refine ⟨⟨fun i => if i ∈ xs then y i else 0,xs,fun i hi => if_neg hi⟩,ext fun i => ?_⟩
  rw [coeff_scale]
  by_cases hi : i ∈ xs
  · simp [hi,hy]
  · simp [hi,h i hi,NatModule.nsmul_zero]

variable [LE J] [LT J] [LawfulOrderLT J] [IsLinearOrder J]
    [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedAdd K]

instance : LT (Formal J K) := ⟨fun x y =>
  ∃ i, x.coeff i < y.coeff i ∧ ∀ j, i < j → x.coeff j = y.coeff j⟩
instance : LE (Formal J K) := ⟨fun x y => x = y ∨ x < y⟩


omit [OrderedAdd K] in
private theorem trans {x y z : Formal J K} (a : x < y) (b : y < z) : x < z := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  by_cases h : i < j
  · exact ⟨j,by rw [ei j h]; exact hj,fun k hk => (ei k (Preorder.lt_trans h hk)).trans (ej k hk)⟩
  have le : j ≤ i := by grind [LawfulOrderLT.lt_iff, le_total]
  by_cases e : i = j
  · subst j; exact ⟨i,Preorder.lt_trans hi hj,fun k hk => (ei k hk).trans (ej k hk)⟩
  have lt : j < i := by rw [LawfulOrderLT.lt_iff]; exact ⟨le,fun a => e (le_antisymm a le)⟩
  exact ⟨i,by rw [← ej i lt]; exact hi,fun k hk => (ei k hk).trans (ej k (Preorder.lt_trans lt hk))⟩

omit [OrderedAdd K] in
private theorem asymm {x y : Formal J K} (a : x < y) (b : y < x) : False := by
  obtain ⟨_,h,_⟩ := trans a b
  exact Preorder.lt_irrefl _ h

private theorem largest (p : J → Prop) (xs : List J) :
    (∀ i ∈ xs, ¬ p i) ∨ ∃ i, p i ∧ ∀ j ∈ xs, i < j → ¬ p j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rcases ih with none | ⟨j,hj,e⟩
    · by_cases h : p i
      · exact .inr ⟨i,h,by grind [Preorder.lt_irrefl]⟩
      exact .inl (by grind)
    right
    by_cases h : j < i ∧ p i
    · exact ⟨i,h.2,by grind [Preorder.lt_irrefl, Preorder.lt_trans]⟩
    exact ⟨j,hj,by grind⟩

instance : IsLinearOrder (Formal J K) where
  le_refl _ := .inl rfl
  le_trans _ _ _ a b := by
    rcases a with rfl | a
    · exact b
    rcases b with rfl | b
    · exact .inr a
    exact .inr (trans a b)
  le_antisymm _ _ a b := by
    rcases a with e | a
    · exact e
    rcases b with e | b
    · exact e.symm
    exact (asymm a b).elim
  le_total x y := by
    obtain ⟨xs,h⟩ := x.finite
    obtain ⟨ys,k⟩ := y.finite
    have outside (i : J) (hi : i ∉ xs ++ ys) : x.coeff i = y.coeff i := by
      simp at hi
      rw [h i hi.1,k i hi.2]
    rcases largest (fun i => x.coeff i ≠ y.coeff i) (xs ++ ys) with all | ⟨i,hi,e⟩
    · exact .inl (.inl (ext fun j => by grind))
    have same (j) (hj : i < j) : x.coeff j = y.coeff j := by grind
    by_cases lt : x.coeff i < y.coeff i
    · exact .inl (.inr ⟨i,lt,same⟩)
    exact .inr (.inr ⟨i,by grind,fun j hj => (same j hj).symm⟩)

instance : LawfulOrderLT (Formal J K) where
  lt_iff x y := by
    constructor
    · exact fun h => ⟨.inr h,fun k => by
        rcases k with rfl | k
        · exact asymm h h
        exact asymm h k⟩
    rintro ⟨e|h,k⟩
    · exact (k (.inl e.symm)).elim
    exact h

instance : OrderedAdd (Formal J K) where
  add_le_left_iff {x y} z := by
    constructor
    rotate_left
    · rintro (e|⟨i,hi,h⟩)
      · exact .inl (by grind)
      simp only [coeff_add] at hi h
      exact .inr ⟨i,by grind,fun j hj => by have := h j hj; grind⟩
    rintro (rfl|⟨i,hi,h⟩)
    · exact .inl rfl
    exact .inr ⟨i,by simp only [coeff_add]; grind,fun j hj => by simp [h j hj]⟩

section
omit [LE J] [LT J] [LawfulOrderLT J] [IsLinearOrder J]
  [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedAdd K]

def single (i : J) (a : K) : Formal J K :=
  ⟨fun j => if j = i then a else 0,[i],fun j hj => if_neg (by simpa using hj)⟩

@[simp] theorem coeff_single (i j : J) (a : K) :
    (single i a).coeff j = if j = i then a else 0 := rfl

theorem single_add (i : J) (a b : K) :
    single i (a+b) = single i a + single i b := by
  apply ext
  intro j
  by_cases e : j = i <;> simp [e,AddCommMonoid.add_zero]

@[simp] theorem single_zero (i : J) : single i (0 : K) = 0 := by
  apply ext; simp

end

section
omit [IsLinearOrder J] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedAdd K]

theorem single_pos (i : J) {a : K} (h : 0 < a) : 0 < single i a :=
  ⟨i,by simpa using h,fun j hj => by simp [Preorder.ne_of_gt hj]⟩

theorem single_neg (i : J) {a : K} (h : a < 0) : single i a < 0 :=
  ⟨i,by simpa using h,fun j hj => by simp [Preorder.ne_of_gt hj]⟩

end

theorem single_polarity (i : J) (a : K) : polarity (single i a) = polarity a := by
  by_cases z : a = 0
  · simp [z,polarity]
  by_cases p : 0 < a
  · have := single_pos i p
    unfold polarity; split <;> grind
  have n := single_neg i (show a < 0 by grind)
  unfold polarity; split <;> grind

omit [LE J] [LawfulOrderLT J] [IsLinearOrder J] [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedAdd K] in
private theorem off (i j : J) (a : K) (h : j ≠ i) :
    (magnitude (single i a)).coeff j = 0 := by
  unfold magnitude
  split <;> simp [h] <;> grind

theorem single_tiny {i j : J} (h : j < i) (a b : K) (ne : single i a ≠ 0) :
    Tiny (magnitude (single j b)) (magnitude (single i a)) := by
  intro n
  refine ⟨i,?_,fun k hk => ?_⟩
  · rw [coeff_scale,off _ _ _ (Preorder.ne_of_gt h),NatModule.nsmul_zero]
    have nz : a ≠ 0 := fun z => ne (by simp [z])
    by_cases l : a < 0
    · simp [magnitude,single_neg i l]; grind
    have p : 0 < a := by grind
    have g := single_pos i p
    simp [magnitude,show ¬ single i a < 0 by grind,p]
  · rw [coeff_scale,off _ _ _ (Preorder.ne_of_gt (Preorder.lt_trans h hk)),
        NatModule.nsmul_zero,off _ _ _ (Preorder.ne_of_gt hk)]

end Formal

variable {J K L I : Type} [LE J] [LT J] [LawfulOrderLT J] [IsLinearOrder J]
    [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] [DecidableEq K] [DecidableLT K]

/-- Interpret every label at its assigned rank. Only the ranks appearing
in this particular reading have to be in strictly descending order. -/
def symbols (b : Basis I K) (rank : L → J) (ls : List L)
    (ordered : ls.Pairwise fun i j => rank j < rank i) :
    Pivot58.Symbols b.directions ls (Formal J K) where
  read i x := Formal.single (rank i) (b.value x)
  plus_eq i _ x y := by rw [b.additive,Formal.single_add]
  sign_eq i _ x := by
    rw [Formal.single_polarity]
    change sgn (b.value x) = polarity (b.value x)
    unfold sgn polarity
    split <;> simp_all
  smaller := ordered.imp fun h a c => Formal.single_tiny h _ _

omit [DecidableEq K] [DecidableLT K] [LE J] [LT J] [LawfulOrderLT J] [IsLinearOrder J] in
theorem field_divisible : Linear.Divisible (Formal J K) := by
  apply Formal.divisible
  intro n x
  have p : 0 < (n+1) • (1 : K) := by
    have := (OrderedAdd.nsmul_lt_nsmul_iff (n+1) (OrderedRing.zero_lt_one (R := K))).mpr
      (Nat.succ_pos n)
    rwa [NatModule.nsmul_zero] at this
  have scale (m : Nat) (y : K) : m • y = (m • (1 : K)) * y := by
    induction m with
    | zero => simp [NatModule.zero_nsmul,Semiring.zero_mul]
    | succ m ih =>
      rw [NatModule.add_one_nsmul,NatModule.add_one_nsmul,Semiring.right_distrib,
        Semiring.one_mul,ih]
  refine ⟨((n+1) • (1 : K))⁻¹ * x,?_⟩
  rw [scale,← Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt p),Semiring.one_mul]

/-- For an isolated finite comparison one may assign consecutive ranks. -/
def rank (ls : List L) (i : L) := ls.length - ls.idxOf i

theorem descending (ls : List L) (nd : ls.Nodup) :
    ls.Pairwise fun i j => rank ls j < rank ls i := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    have old (j) (hj : j ∈ ls) : rank (a::ls) j = rank ls j := by
      have ne : a ≠ j := by grind
      have b : (a == j) = false := by simp [ne]
      simp [rank,List.idxOf_cons,b]
    rw [List.pairwise_cons]
    refine ⟨fun j hj => ?_,(ih n).imp_of_mem fun {i j} hi hj t => ?_⟩
    · rw [old j hj]
      simp [rank]
      omega
    rw [old i hi,old j hj]
    exact t

open Sweep
theorem names_nodup (d : Directions I) (o : Pivot.OrderTable L) (ls : Enum L)
    (nd : ls.list.Nodup) (n : Nat) (s : Bool) : (Pivot.names d o ls n s).Nodup := by
  have fin : (List.finRange n).Nodup := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj lt e
    rw [List.getElem_finRange,List.getElem_finRange] at e
    exact Nat.ne_of_lt lt (congrArg Fin.val e)
  have ord : (Pivot.ordered d o ls n s).Nodup := by
    apply (List.mergeSort_perm _ _).nodup_iff.mpr
    refine List.pairwise_flatMap.mpr ⟨fun _ _ =>
      List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (congrArg Prod.snd e)) fin),?_⟩
    refine List.Pairwise.imp ?_ nd
    intro _ _ ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst e)
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ ord
  intro x y ne e
  have t := (Prod.mk.inj e).2
  exact ne (Prod.ext (Prod.mk.inj t).1 (Fin.ext (Prod.mk.inj t).2))

end EH26.Frame.Describe60
