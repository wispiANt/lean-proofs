module

public import EH26.ExtractEntropy
public import EH26.Lower85.Interface
public import EH26.Lower85.Path
public import EH26.Lower85.Ranks

/-! The counting column of a homogeneous type. Leaves are the padded letters,
blocks are the prior blocks of the code, and the path of a letter comes from its
rank ideal. A and B are the largest cup and cap cost at prices j. -/

@[expose] public section
namespace Connect
open Erdos838.Core EH25.Opt

/-- Blocks as a relation, for letters in either order. -/
theorem block_iff (a : Code) (j x y : Nat) : a.block j x = a.block j y ↔ dist a x y ≤ j := by
  rcases Nat.le_total x y with h|h
  · rw [dist_lt a h,a.same_block h]
  · rw [dist_comm,dist_lt a h,← a.same_block h]; exact eq_comm

theorem prior_iff (a : Code) (j : Nat) (x y : Option Nat) :
    a.prior j x = a.prior j y ↔ dist a (Code.rank x) (Code.rank y) ≤ j := by
  rw [← block_iff]
  constructor
  · intro h
    have := congrArg Code.rank h
    rwa [Code.prior,Code.prior,Code.rank_letter,Code.rank_letter] at this
  · intro h; rw [Code.prior,Code.prior,h]

noncomputable def leafPath (a : Code) (x : Option Nat) : Nat → Nat :=
  path (Ideal a (Code.rank x)) (top a true) (top a false)

theorem shape (a : Code) (v : Nat) : Shape (Ideal a v) (top a true) (top a false) :=
  ⟨fun _ _ _ _ h p q => h.down p q,fun _ _ h => h.bound⟩

variable {a : Code} {k B : Nat} {f : Nat → Rat}

/-- A letter of positive mass is an actual letter of the type. -/
theorem actual (sup : ∀ j, a.last ≤ j → f j = 0) (x : Option Nat)
    (h : 0 < pad (List.range (B-1)) f x) : Code.rank x ≤ a.last := by
  cases x with
  | none => exact Nat.zero_le _
  | some j =>
    apply Nat.lt_of_not_le
    intro b
    have := sup j b
    change 0 < f j at h
    grind

theorem column (g : Homog a) (l : a.Legal k B) (law : Law (List.range (B-1)) f)
    (sup : ∀ j, a.last ≤ j → f j = 0) :
    Count.Column (top a true) (top a false) (k-1) (padded (List.range (B-1)))
      (padded (List.range (B-1))) a.prior (pad (List.range (B-1)) f) (leafPath a) := by
  have hB : 1 ≤ B := by have := l.1; omega
  have pos : ∀ x y, x < y → y ≤ a.last → 1 ≤ a.edge x y := fun x y h h' => (a.edge_range l h h').1
  have act := fun x h => actual (B:=B) sup x h
  refine ⟨?_,fun j _ x hx => a.prior_mem B hB j x hx,pad_nonneg _ _ law.1 law.2.1,
    pad_total _ _,?_,?_,fun x _ _ => (shape a _).start,fun x _ _ => path_stop,
    fun x _ _ t _ => (shape a _).step t,?_⟩
  · rw [padded,List.nodup_cons]
    exact ⟨by simp,List.Pairwise.map some (fun i j h e => h (Option.some.inj e)) List.nodup_range⟩
  · intro j _ x _ x' _ _ _ h
    rw [prior_iff] at h ⊢
    omega
  · intro x _ x' _ hx hx'
    rw [prior_iff]
    have px := act x hx
    have px' := act x' hx'
    have le : min (Code.rank x) (Code.rank x') ≤ max (Code.rank x) (Code.rank x') := by omega
    apply (a.edge_le le _).mpr
    intro i _ hi
    have := (l.2 i (by omega)).2
    omega
  · have main (j : Nat) (x x' : Option Nat) (hx' : Code.rank x' ≤ a.last)
        (lt : Code.rank x < Code.rank x') (e : a.edge (Code.rank x) (Code.rank x') = j+1) :
        ∃ t ≤ top a true + top a false, ∃ X,
          (∀ z, a.prior j z = a.prior j x → leafPath a z t ≤ X) ∧
          (∀ z, Code.rank z ≤ a.last → a.prior j z = a.prior j x' → X + (j+1) ≤ leafPath a z t) := by
      obtain ⟨X,Z,lo,hi⟩ := common_square g pos lt hx'
      rw [e] at lo hi
      have self : dist a (Code.rank x') (Code.rank x') < j+1 := by
        have := (prior_iff a j x' x').mp rfl; omega
      have b := (hi _ hx' self).bound
      refine ⟨top a false + X - Z,by omega,X,?_,?_⟩
      · intro z hz
        have := (prior_iff a j z x).mp hz
        exact (shape a _).low (by omega) (lo _ (by omega))
      · intro z pz hz
        have := (prior_iff a j z x').mp hz
        exact (shape a _).high (by omega) (hi _ pz (by omega))
    intro j _ x _ x' _ hx hx' same diff
    have px := act x hx
    have px' := act x' hx'
    rw [prior_iff] at same
    rw [Ne,prior_iff] at diff
    rcases Nat.lt_trichotomy (Code.rank x) (Code.rank x') with lt|eq|gt
    · rw [dist_lt a (Nat.le_of_lt lt)] at same diff
      obtain ⟨t,ht,X,u,v⟩ := main j x x' px' lt (by omega)
      exact ⟨t,ht,X,.inl ⟨fun z _ _ h => u z h,fun z _ w h => v z (act z w) h⟩⟩
    · rw [eq,dist_lt a (Nat.le_refl _),a.edge_diag] at diff
      omega
    · rw [dist_comm,dist_lt a (Nat.le_of_lt gt)] at same diff
      obtain ⟨t,ht,X,u,v⟩ := main j x' x px gt (by omega)
      exact ⟨t,ht,X,.inr ⟨fun z _ _ h => u z h,fun z _ w h => v z (act z w) h⟩⟩

/-- T = A + B is the tariff in units 1/k. -/
theorem longest_top (k : Nat) (es : List (List Nat)) :
    longest (EH26.Extract.price k) es =
      (((es.map List.sum).foldr max 0 : Nat) : Rat) * EH26.Extract.unit k := by
  have one (e : List Nat) : total e (EH26.Extract.price k) = ((e.sum : Nat) : Rat) * EH26.Extract.unit k := by
    induction e with
    | nil => simp [total]
    | cons j e ih =>
      rw [total,ih,List.sum_cons,Rat.natCast_add,EH26.Extract.price]
      grind
  have u : 0 ≤ EH26.Extract.unit k := by
    rcases Nat.eq_zero_or_pos k with e|e
    · subst e; decide +kernel
    · unfold EH26.Extract.unit
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr e))
  induction es with
  | nil => simp [longest]
  | cons e es ih =>
    rw [longest,ih,one,List.map_cons,List.foldr_cons]
    have mx (x y : Rat) : max x y = if x ≤ y then y else x := rfl
    rw [mx]
    rcases Nat.le_total e.sum ((es.map List.sum).foldr max 0) with h|h
    · rw [Nat.max_eq_right h,if_pos (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) u)]
    · rw [Nat.max_eq_left h]
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) u
      split
      · grind
      · rfl

theorem tariff_top (k : Nat) (r : EH26.Extract.Row) :
    EH26.Extract.tariff k r =
      ((top r.code true + top r.code false : Nat) : Rat) * EH26.Extract.unit k := by
  unfold EH26.Extract.tariff Chains.cost Code.chains
  dsimp only
  rw [longest_top,longest_top,Rat.natCast_add,Rat.add_mul]
  rfl

end Connect
