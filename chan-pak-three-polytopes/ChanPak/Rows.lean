module

public import ChanPak.Incidence

@[expose] public section


open scoped Classical Matrix
open Set
noncomputable section
namespace ChanPak.Wire
open Kind
variable {P Q : Marked} {n : ℕ}

def readAt (f : E n) : Option (Fin n) → ℝ
  | none => 0
  | some j => f j

def holds (r : Row n) (f : E n) : Prop :=
  readAt f r.pos - readAt f r.neg ≤ (r.rhs.val : ℝ)

def poly (T : Out n) (k : Fin 3) : Set (E n) :=
  {f | ∀ r ∈ T, ∀ l, holds (r k l) f}

def support : Option (Fin n) → Set (Fin n)
  | none => ∅
  | some j => {j}

def matrix (T : Out n) (k : Fin 3) : Matrix (Fin T.length × Bool) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (support (T.get i.1 k i.2).pos).indicator 1 j -
    (support (T.get i.1 k i.2).neg).indicator 1 j

theorem tu (T : Out n) (k : Fin 3) : (matrix T k).IsTotallyUnimodular := by
  have small (a : Option (Fin n)) : (support a).Subsingleton := by cases a <;> simp [support]
  have h : (matrix T k)ᵀ.IsTotallyUnimodular :=
    Matrix.isTotallyUnimodular_of_col_eq_indicator_sub_indicator
      fun i => ⟨_,_,small (T.get i.1 k i.2).pos,small (T.get i.1 k i.2).neg, fun _ => rfl⟩
  exact h.transpose

theorem matrix_spec (T : Out n) (k : Fin 3) (f : E n) :
    f ∈ poly T k ↔ ∀ i : Fin T.length × Bool, ∑ j, ((matrix T k i j) : ℝ) * f j ≤
      ((T.get i.1 k i.2).rhs.val : ℝ) := by
  have s (a : Option (Fin n)) :
      ∑ j, (((support a).indicator (1 : Fin n → ℤ) j : ℤ) : ℝ) * f j = readAt f a := by
    cases a <;> simp [support, readAt, Set.indicator, ite_mul]
  simp only [poly, mem_ofPred_eq, matrix, Matrix.of_apply, Int.cast_sub, sub_mul,
    Finset.sum_sub_distrib, s, Prod.forall, holds]
  constructor
  · exact fun h i l => h _ (List.get_mem _ _) l
  · intro h r hr l
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h i l

theorem facts_iff (e : Fin n ≃ Idx P Q) (p q d t : Fin 4)
    (ht : (t.val : ℝ) = p.val + (q.val : ℝ)) (f : E n) :
    (∀ r ∈ facts P Q, ∀ l, holds (makeRow e r p q d t l) f) ↔
      f ∈ body e p.val q.val d.val := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      have a := h ⟨left,u i,none⟩ (.inl ⟨i,rfl⟩)
      simpa [holds, makeRow, rev, bound, readAt, and_comm] using a
    · intro j
      have a := h ⟨right,v j,none⟩ (.inr (.inl ⟨j,rfl⟩))
      simpa [holds, makeRow, rev, bound, readAt, and_comm] using a
    · intro i j hij
      have a := h ⟨leP,u i,some (u j)⟩ (.inr (.inr (.inr (.inr (.inl ⟨i,j,hij,rfl⟩))))) false
      simpa [holds, makeRow, rev, bound, readAt] using a
    · intro i j hij
      have a := h ⟨leQ,v i,some (v j)⟩ (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j,hij,rfl⟩)))))) false
      simpa [holds, makeRow, rev, bound, readAt] using a
    · have a := h ⟨mark,w,none⟩ (.inr (.inr (.inl rfl)))
      simpa [holds, makeRow, rev, bound, readAt, ht, and_comm] using a
    · intro i hi
      have a := h ⟨fromP,w,some (u i)⟩
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))))) false
      simpa [holds, makeRow, rev, bound, readAt] using a
    · intro j hj
      have a := h ⟨fromQ,w,some (v j)⟩
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j,hj,rfl⟩))))))) false
      simpa [holds, makeRow, rev, bound, readAt] using a
    · have a := h ⟨extra,z,none⟩ (.inr (.inr (.inr (.inl rfl))))
      simpa [holds, makeRow, rev, bound, readAt, and_comm] using a
  · rintro ⟨hu,hv,hP,hQ,hw,ha,hb,hz⟩ r
      (⟨i,rfl⟩|⟨j,rfl⟩|rfl|rfl|⟨i,j,hij,rfl⟩|⟨i,j,hij,rfl⟩|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · simpa [holds, makeRow, rev, bound, readAt, and_comm] using hu i
    · simpa [holds, makeRow, rev, bound, readAt, and_comm] using hv j
    · simpa [holds, makeRow, rev, bound, readAt, ht, and_comm] using hw
    · simpa [holds, makeRow, rev, bound, readAt, and_comm] using hz
    · simpa [holds, makeRow, rev, bound, readAt] using hP hij
    · simpa [holds, makeRow, rev, bound, readAt] using hQ hij
    · simpa [holds, makeRow, rev, bound, readAt] using ha i hi
    · simpa [holds, makeRow, rev, bound, readAt] using hb j hj

theorem output_correct (e : Fin n ≃ Idx P Q) {L : List (Inc (Idx P Q))}
    (hL : ∀ r, r ∈ L ↔ r ∈ facts P Q) :
    let T := L.map (bundle e)
    poly T 0 = body e 2 1 1 ∧ poly T 1 = body e 1 2 1 ∧ poly T 2 = body e 1 1 0 := by
  have eq (k : Fin 3) (f : E n) : f ∈ poly (L.map (bundle e)) k ↔
      ∀ r ∈ facts P Q, ∀ l, holds (bundle e r k l) f := by
    simp [poly, hL]
  refine ⟨?_,?_,?_⟩
  · ext f
    simpa using (eq 0 f).trans (facts_iff e 2 1 1 3 (by norm_num) f)
  · ext f
    simpa using (eq 1 f).trans (facts_iff e 1 2 1 3 (by norm_num) f)
  · ext f
    simpa using (eq 2 f).trans (facts_iff e 1 1 0 2 (by norm_num) f)
end ChanPak.Wire
