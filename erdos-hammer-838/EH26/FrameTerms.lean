module

public import EH26.FrameMatrix

/-! The multilinear leading term rule for observations on
tuples with arbitrary finitely many roles and individual dimensions. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable {R : Type}

abbrev Key (dim : R → Nat) := (r : R) → Fin (dim r)
abbrev Columns (F : Type) (dim : R → Nat) := (r : R) → Col F (dim r)

variable {dim : R → Nat}

def monomial (U : Columns F dim) (k : Key dim) (c : F) (rs : List R) :=
  rs.foldr (fun r x => U r (k r) * x) c

def cost (u : Columns G dim) (k : Key dim) (c : G) (rs : List R) :=
  rs.foldr (fun r x => u r (k r) + x) c

def valuationCols (v : Valuation F G) (U : Columns F dim) : Columns G dim :=
  fun r => values v (U r)

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem term (v : Valuation F G) (U : Columns F dim) (pos : ∀ r s, 0 < U r s)
    (k : Key dim) (c : F) (rs : List R) :
    (monomial U k c rs = 0 ↔ c = 0) ∧ (0 < monomial U k c rs ↔ 0 < c) ∧
      (c ≠ 0 → v.val (monomial U k c rs) = cost (valuationCols v U) k (v.val c) rs) := by
  induction rs with
  | nil => exact ⟨Iff.rfl,Iff.rfl,fun _ => rfl⟩
  | cons r rs ih =>
    have p := pos r (k r)
    have nz := Preorder.ne_of_gt p
    change (U r (k r) * monomial U k c rs = 0 ↔ c = 0) ∧
      (0 < U r (k r) * monomial U k c rs ↔ 0 < c) ∧
      (c ≠ 0 → v.val (U r (k r) * monomial U k c rs) = _)
    refine ⟨?_,?_,?_⟩
    · exact ⟨fun h => ih.1.mp ((Field.of_mul_eq_zero h).resolve_left nz),
        fun h => by rw [ih.1.mpr h,Semiring.mul_zero]⟩
    · rw [← ih.2.1,← Field.IsOrdered.mul_lt_mul_iff_of_pos_left (a:=0) (b:=monomial U k c rs) p,Semiring.mul_zero]
    · intro ne
      rw [v.mul nz (mt ih.1.mp ne),ih.2.2 ne]
      rfl

/-- The checker may use this rule without the growth or
indiscernibility assumptions used to obtain a winning key. -/
theorem observation (v : Valuation F G) (U : Columns F dim) (pos : ∀ r s, 0 < U r s)
    (rs : List R) (keys : List (Key dim)) (nd : keys.Nodup) (c : Key dim → F)
    (k : Key dim) (mem : k ∈ keys) (nz : c k ≠ 0)
    (wins : ∀ j ∈ keys, j ≠ k → c j ≠ 0 →
       cost (valuationCols v U) j (v.val (c j)) rs <
       cost (valuationCols v U) k (v.val (c k)) rs) :
    let T := total keys (fun j => monomial U j (c j) rs)
    T ≠ 0 ∧ (0 < T ↔ 0 < c k) ∧
      v.val T = cost (valuationCols v U) k (v.val (c k)) rs := by
  classical
  have e (j : Key dim) := term v U pos j (c j) rs
  have lead := total_leader v keys nd k mem (fun j => monomial U j (c j) rs)
    (mt (e k).1.mp nz) (by
      intro j hj ne nonzero
      have nc : c j ≠ 0 := mt (e j).1.mpr nonzero
      simp only [(e j).2.2 nc,(e k).2.2 nz]
      exact wins _ hj ne nc)
  exact ⟨lead.1,lead.2.1.trans (e k).2.1,lead.2.2.trans ((e k).2.2 nz)⟩

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem cost_const {u w : Columns G dim} (k : Key dim) (c : G) (rs : List R)
    (e : ∀ r ∈ rs, u r = w r) : cost u k c rs = cost w k c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change u r (k r) + cost u k c rs = w r (k r) + cost w k c rs
    rw [e _ (by simp),ih fun s hs => e _ (List.mem_cons_of_mem _ hs)]

theorem cost_shift {u w : Columns G dim} (k : Key dim) (c : G) (rs : List R)
    (nd : rs.Nodup) (r : R) (mem : r ∈ rs) (e : ∀ s, s ≠ r → u s = w s) :
    cost w k c rs - cost u k c rs = w r (k r) - u r (k r) := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    change (w a (k a) + cost w k c rs) - (u a (k a) + cost u k c rs) = _
    rcases List.mem_cons.mp mem with rfl | hr
    · have := cost_const (u:=u) (w:=w) k c rs
        (fun s hs => e s (fun eq => out (eq ▸ hs)))
      grind
    · rw [e a (fun eq => out (eq.symm ▸ hr))]
      have := ih tail hr
      grind

end EH26.Frame
