module

public import Diamonds.Quad
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The number of diamonds as a function of the sign matrix

`sgn T` is the Seidel matrix of `T`. With `Q = tr (S Sᵀ)²` this file proves
`96 δ = n² (n - 1) (n - 2) - 3 (Q - n (n - 1)²)`, which is Proposition 3 of arXiv:1906.04672 with
`Q = n (n - 1)² + 2 ∑_{i < j} m_ij²`. The proof sums a pointwise identity over four vertices.
-/

namespace TournamentDiamonds
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

/-- The sign (Seidel) matrix of a tournament. -/
noncomputable def sgn (T : Tournament V) (i j : V) : ℚ :=
  if T.arc i j then 1 else if T.arc j i then -1 else 0

theorem sgn_self (T : Tournament V) (i : V) : sgn T i i = 0 := by simp [sgn, T.irrefl]

theorem sgn_skew (T : Tournament V) (i j : V) : sgn T j i = - sgn T i j := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [sgn, h1]
  · have := T.oneArc i j e
    simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sgn_sq (T : Tournament V) (i j : V) :
    sgn T i j * sgn T i j = 1 - if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst e; simp [sgn_self]
  · have := T.oneArc i j e
    simp only [sgn, if_neg e]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sgn_ne (T : Tournament V) {i j : V} (h : i ≠ j) :
    sgn T i j = if T.arc i j then 1 else -1 := by
  have := T.oneArc i j h
  simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | rfl

/-- The product of the signs along the 4-cycle `x z y w`. -/
noncomputable def P (T : Tournament V) (x y z w : V) : ℚ :=
  sgn T x z * sgn T y z * sgn T x w * sgn T y w

/-- The pointwise identity on four distinct vertices. -/
theorem four_ind (T : Tournament V) {x y z w : V} (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    4 * (if T.IsDiamond {x, y, z, w} then (1 : ℚ) else 0) =
      1 - (P T x y z w + P T x z y w + P T x w y z) := by
  have e : (T.IsDiamond {x, y, z, w}) = _ := propext (T.isDiamond_iff xy xz xw yz yw zw)
  simp only [e, P, sgn_skew T y z, sgn_skew T y w, sgn_skew T z w, sgn_ne T xy, sgn_ne T xz,
    sgn_ne T xw, sgn_ne T yz, sgn_ne T yw, sgn_ne T zw, Tournament.test]
  by_cases p : T.arc x y <;> by_cases q : T.arc x z <;> by_cases r : T.arc x w <;>
    by_cases s : T.arc y z <;> by_cases t : T.arc y w <;> by_cases u : T.arc z w <;>
    simp [p, q, r, s, t, u] <;> norm_num

/-! ### Every 4-set is listed 24 times -/

/-- Functions on `Fin 4` are quadruples. -/
def quadEquiv (V : Type*) : (Fin 4 → V) ≃ V × V × V × V where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem sum_quad (g : V → V → V → V → ℚ) :
    ∑ f : Fin 4 → V, g (f 0) (f 1) (f 2) (f 3) = ∑ x, ∑ y, ∑ z, ∑ w, g x y z w := by
  rw [← (quadEquiv V).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem range_quad (f : Fin 4 → V) : Set.range f = {f 0, f 1, f 2, f 3} := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The embeddings of `Fin 4` with a given 4-element range. -/
theorem card_range_eq {S : Set V} (hS : S.ncard = 4) :
    (univ.filter fun f : Fin 4 ↪ V => Set.range f = S).card = 24 := by
  have cS : Fintype.card S = 4 := by rw [← Nat.card_eq_fintype_card]; exact hS
  have e : {f : Fin 4 ↪ V // Set.range f = S} ≃ (Fin 4 ≃ S) :=
    { toFun := fun f => (Equiv.ofInjective f.1 f.1.injective).trans (Equiv.subtypeEquivRight fun v => by rw [f.2])
      invFun := fun g => ⟨g.toEmbedding.trans (Function.Embedding.subtype _), by
        ext v
        constructor
        · rintro ⟨i, rfl⟩; exact (g i).2
        · intro hv; exact ⟨g.symm ⟨v, hv⟩, by simp⟩⟩
      left_inv := fun f => by ext i; rfl
      right_inv := fun g => by ext i; rfl }
  have c := Fintype.card_equiv (Fintype.equivFinOfCardEq cS).symm
  rw [← Fintype.card_subtype, Fintype.card_congr e, c]
  rfl

theorem count_embeddings (T : Tournament V) :
    24 * (T.diamondCount : ℚ) =
      ∑ f : Fin 4 ↪ V, if T.IsDiamond (Set.range f) then 1 else 0 := by
  rw [Finset.sum_boole]
  have h := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun f : Fin 4 ↪ V =>
    T.IsDiamond (Set.range f)) (t := T.diamonds.toFinset) (f := fun f : Fin 4 ↪ V => Set.range f)
    (by
      intro f hf
      exact Finset.mem_coe.mpr (Set.mem_toFinset.mpr (Finset.mem_filter.mp hf).2))
  have h2 : ∀ S ∈ T.diamonds.toFinset, ((univ.filter fun f : Fin 4 ↪ V =>
      T.IsDiamond (Set.range f)).filter fun f : Fin 4 ↪ V => Set.range f = S).card = 24 := by
    intro S hS
    have hS' : T.IsDiamond S := Set.mem_toFinset.mp hS
    rw [Finset.filter_filter, ← card_range_eq hS'.ncard]
    congr 1; ext f; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hS', h⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h
  rw [h, Tournament.diamondCount, Set.ncard_eq_toFinset_card']
  push_cast; ring

/-! ### Summation -/

/-- `Q = tr (S Sᵀ)²`, the sum of the squares of all entries of `S Sᵀ`. -/
noncomputable def Q (T : Tournament V) : ℚ := ∑ x, ∑ y, (∑ z, sgn T x z * sgn T y z) ^ 2

/-- The order of the tournament. -/
noncomputable abbrev ord (V : Type*) [Fintype V] : ℚ := (Fintype.card V : ℚ)

theorem sum_sq (T : Tournament V) (x : V) : ∑ z, sgn T x z * sgn T x z = ord V - 1 := by
  simp [sgn_sq, sum_sub_distrib]

theorem sum_embedding (g : V → V → V → V → ℚ) :
    ∑ f : Fin 4 ↪ V, g (f 0) (f 1) (f 2) (f 3) =
      ∑ x, ∑ y, ∑ z, ∑ w, if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
        then g x y z w else 0 := by
  rw [← sum_quad fun x y z w => if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
        then g x y z w else 0]
  have inj : ∀ f : Fin 4 → V, (f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧
      f 2 ≠ f 3) ↔ Function.Injective f := by
    intro f
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun e => absurd (h e) (by decide)
  simp only [inj]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Function.Injective) _ (by simp),
    ← (Equiv.subtypeInjectiveEquivEmbedding (Fin 4) V).sum_comp]
  rfl

/-- The sum of the 4-cycle products over all quadruples of distinct vertices. -/
theorem sum_P (T : Tournament V) :
    ∑ f : Fin 4 ↪ V, P T (f 0) (f 1) (f 2) (f 3) =
      Q T - 2 * (ord V * (ord V - 1) ^ 2) + ord V * (ord V - 1) := by
  rw [sum_embedding]
  have h1 : ∀ x y z w, (if x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
      then P T x y z w else 0) = P T x y z w - (if x = y then P T x y z w else 0) -
        (if z = w then P T x y z w else 0) +
        (if x = y then if z = w then P T x y z w else 0 else 0) := by
    intro x y z w
    by_cases xz : x = z
    · subst xz; simp [P, sgn_self]
    by_cases xw : x = w
    · subst xw; simp [P, sgn_self]
    by_cases yz : y = z
    · subst yz; simp [P, sgn_self]
    by_cases yw : y = w
    · subst yw; simp [P, sgn_self]
    by_cases xy : x = y <;> by_cases zw : z = w <;> simp [xz, xw, yz, yw, xy, zw]
  simp only [h1, sum_add_distrib, sum_sub_distrib]
  have q1 : ∑ x, ∑ y, ∑ z, ∑ w, P T x y z w = Q T := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by simp only [P]; ring
  have q2 : ∑ x, ∑ y, ∑ z, ∑ w, (if x = y then P T x y z w else 0) =
      ord V * (ord V - 1) ^ 2 := by
    have : ∀ x, ∑ y, ∑ z, ∑ w, (if x = y then P T x y z w else 0) = (ord V - 1) ^ 2 := by
      intro x
      rw [sum_eq_single x (fun y _ h => by simp [Ne.symm h]) (by simp), sq, ← sum_sq T x,
        sum_mul_sum]
      exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by simp only [P, if_true]; ring
    simp only [this]; simp
  have q3 : ∑ x, ∑ y, ∑ z, ∑ w, (if z = w then P T x y z w else 0) =
      ord V * (ord V - 1) ^ 2 := by
    have c : ∀ z, ∑ x, sgn T x z * sgn T x z = ord V - 1 := fun z => by
      rw [← sum_sq T z]; exact sum_congr rfl fun x _ => by rw [sgn_skew T x z]; ring
    have : ∑ x, ∑ y, ∑ z, ∑ w, (if z = w then P T x y z w else 0) =
        ∑ z, (∑ x, sgn T x z * sgn T x z) * (∑ y, sgn T y z * sgn T y z) := by
      simp only [sum_ite_eq, mem_univ, if_true, sum_mul_sum]
      rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
      simp only [P]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
    rw [this]; simp only [c]; simp [sq]
  have q4 : ∑ x, ∑ y, ∑ z, ∑ w, (if x = y then if z = w then P T x y z w else 0 else 0) =
      ord V * (ord V - 1) := by
    have : ∀ x, ∑ y, ∑ z, ∑ w, (if x = y then if z = w then P T x y z w else 0 else 0) =
        ord V - 1 := by
      intro x
      rw [sum_eq_single x (fun y _ h => by simp [Ne.symm h]) (by simp), ← sum_sq T x]
      refine sum_congr rfl fun z _ => ?_
      have h := sgn_sq T x z
      by_cases e : x = z
      · subst e; simp [P, sgn_self]
      · simp only [if_true, sum_ite_eq, mem_univ, P]
        simp only [e, if_false, sub_zero] at h
        linear_combination (sgn T x z * sgn T x z) * h
    simp only [this]; simp [ord]; ring
  rw [q1, q2, q3, q4]; ring

/-- Permuting the four vertices. -/
theorem sum_perm (g : V → V → V → V → ℚ) (e : Equiv.Perm (Fin 4)) :
    ∑ f : Fin 4 ↪ V, g (f (e 0)) (f (e 1)) (f (e 2)) (f (e 3)) =
      ∑ f : Fin 4 ↪ V, g (f 0) (f 1) (f 2) (f 3) := by
  rw [← (Equiv.embeddingCongr e (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun f _ => ?_
  simp [Equiv.embeddingCongr]

theorem cast_descFactorial_four (n : ℕ) :
    ((n.descFactorial 4 : ℕ) : ℚ) = (n : ℚ) * (n - 1) * (n - 2) * (n - 3) := by
  rcases n with _ | _ | _ | n
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show n + 1 + 1 + 1 - 3 = n by omega, show n + 1 + 1 + 1 - 2 = n + 1 by omega,
      show n + 1 + 1 + 1 - 1 = n + 2 by omega]
    push_cast; ring

/-- **Diamonds from the sign matrix.** -/
theorem diamondCount_eq (T : Tournament V) :
    96 * (T.diamondCount : ℚ) = ord V ^ 2 * (ord V - 1) * (ord V - 2)
      - 3 * (Q T - ord V * (ord V - 1) ^ 2) := by
  have h := count_embeddings T
  have h2 : ∀ f : Fin 4 ↪ V, 4 * (if T.IsDiamond (Set.range f) then (1 : ℚ) else 0) =
      1 - (P T (f 0) (f 1) (f 2) (f 3) + P T (f 0) (f 2) (f 1) (f 3) +
        P T (f 0) (f 3) (f 1) (f 2)) := by
    intro f
    have n : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
    rw [range_quad f]
    exact four_ind T (n 0 1 (by decide)) (n 0 2 (by decide)) (n 0 3 (by decide))
      (n 1 2 (by decide)) (n 1 3 (by decide)) (n 2 3 (by decide))
  have h3 : 4 * ∑ f : Fin 4 ↪ V, (if T.IsDiamond (Set.range f) then (1 : ℚ) else 0) =
      (Fintype.card (Fin 4 ↪ V) : ℚ) - 3 * ∑ f : Fin 4 ↪ V, P T (f 0) (f 1) (f 2) (f 3) := by
    rw [mul_sum, sum_congr rfl fun f _ => h2 f, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
    have d1 : ∑ f : Fin 4 ↪ V, P T (f 0) (f 2) (f 1) (f 3) =
      ∑ f : Fin 4 ↪ V, P T (f 0) (f 1) (f 2) (f 3) :=
      sum_perm (V := V) (P T) (Equiv.swap 1 2)
    have d2 : ∑ f : Fin 4 ↪ V, P T (f 0) (f 3) (f 1) (f 2) =
      ∑ f : Fin 4 ↪ V, P T (f 0) (f 1) (f 2) (f 3) := by
      rw [← sum_perm (V := V) (P T) (Equiv.swap 1 3)]
      refine sum_congr rfl fun f _ => ?_
      show P T (f 0) (f 3) (f 1) (f 2) = P T (f 0) (f 3) (f 2) (f 1)
      simp only [P]; ring
    rw [d1, d2]; simp; ring
  have cd : (Fintype.card (Fin 4 ↪ V) : ℚ) =
      ord V * (ord V - 1) * (ord V - 2) * (ord V - 3) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact cast_descFactorial_four _
  rw [sum_P, cd] at h3
  linear_combination 4 * h + h3

/-- The same formula for an explicit integer sign matrix. -/
theorem diamondCount_of_int (T : Tournament V) (s : V → V → ℤ) (hs : ∀ i j, sgn T i j = s i j)
    (n : ℕ) (hn : Fintype.card V = n) (q : ℤ)
    (hq : ∑ x, ∑ y, (∑ z, s x z * s y z) ^ 2 = q) :
    96 * (T.diamondCount : ℚ) = (n : ℚ) ^ 2 * (n - 1) * (n - 2) - 3 * (q - n * (n - 1) ^ 2) := by
  have : Q T = q := by
    rw [← hq]; simp only [Q, hs]; push_cast; rfl
  rw [diamondCount_eq, this]
  simp only [ord, hn]

end TournamentDiamonds
