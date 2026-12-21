module

public import EH26.FrameTerms

@[expose] public section

/-! Necessity of a single leading key over a whole color pattern.
Vary a role with different subscripts, fixing every other role. -/
namespace EH26.Frame
open Lean.Grind Std
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable {R X : Type} {dim : R → Nat}

def Vary (u : X → Columns G dim) : Prop :=
  ∀ r, ∃ x y, (∀ s, s ≠ r → u x s = u y s) ∧
    ∀ i j, i < j → u y r i - u x r i < u y r j - u x r j

theorem distinct_cost {u : X → Columns G dim} (vary : Vary u)
    (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs) {j k : Key dim} (ne : j ≠ k)
    (a b : G) : ¬∀ x, cost (u x) j a rs = cost (u x) k b rs := by
  intro all
  apply ne
  funext r
  obtain ⟨x,y,fix,grow⟩ := vary r
  have e := cost_shift j a rs nd r (full r) fix
  rw [all x,all y,cost_shift k b rs nd r (full r) fix] at e
  rcases LinearOrder.trichotomy (j r) (k r) with lt | eq | gt
  · exact False.elim (Preorder.ne_of_lt (grow _ _ lt) e.symm)
  · exact eq
  · exact False.elim (Preorder.ne_of_lt (grow _ _ gt) e)

def score (v : Valuation F G) (U : X → Columns F dim) (rs : List R)
    (c : Key dim → F) (x : X) (j : Key dim) :=
  cost (valuationCols v (U x)) j (v.val (c j)) rs

def Homogeneous (v : Valuation F G) (U : X → Columns F dim) (rs : List R)
    (keys : List (Key dim)) (c : Key dim → F) : Prop :=
  ∀ j ∈ keys, ∀ k ∈ keys, c j ≠ 0 → c k ≠ 0 → ∀ x y,
    score v U rs c x j ≤ score v U rs c x k →
      score v U rs c y j ≤ score v U rs c y k

def Winner (v : Valuation F G) (U : X → Columns F dim) (rs : List R)
    (keys : List (Key dim)) (c : Key dim → F) (k : Key dim) : Prop :=
  k ∈ keys ∧ c k ≠ 0 ∧ ∀ x, ∀ j ∈ keys, j ≠ k → c j ≠ 0 →
    score v U rs c x j < score v U rs c x k

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem winner (v : Valuation F G) (U : X → Columns F dim)
    (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs)
    (keys : List (Key dim)) (c : Key dim → F)
    (vary : Vary (fun x => valuationCols v (U x)))
    (hom : Homogeneous v U rs keys c) (x : X) (nz : ∃ j ∈ keys, c j ≠ 0) :
    ∃ k, Winner v U rs keys c k := by
  obtain ⟨k,hk,nk,lead⟩ := largest (score v U rs c x) (fun j => c j ≠ 0) keys nz
  refine ⟨k,hk,nk,?_⟩
  intro y j hj ne nj
  have le t := hom j hj k hk nj nk x t (lead _ hj nj)
  by_cases ge : score v U rs c y k ≤ score v U rs c y j
  · exact False.elim (distinct_cost vary rs nd full ne (v.val (c j)) (v.val (c k))
      (fun t => le_antisymm (le t) (hom k hk j hj nk nj y t ge)))
  grind

def evaluation (U : Columns F dim) (rs : List R) (keys : List (Key dim))
    (c : Key dim → F) := total keys (fun j => monomial U j (c j) rs)

theorem expansion (v : Valuation F G) (U : X → Columns F dim)
    (pos : ∀ x r s, 0 < U x r s) (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs)
    (keys : List (Key dim)) (unique : keys.Nodup) (c : Key dim → F)
    (vary : Vary (fun x => valuationCols v (U x)))
    (hom : Homogeneous v U rs keys c) (x : X) :
    ((∀ j ∈ keys, c j = 0) ∧ ∀ y, evaluation (U y) rs keys c = 0) ∨
      ∃ k, Winner v U rs keys c k ∧ ∀ y,
        evaluation (U y) rs keys c ≠ 0 ∧ (0 < evaluation (U y) rs keys c ↔ 0 < c k) ∧
        v.val (evaluation (U y) rs keys c) = score v U rs c y k := by
  by_cases e : ∃ j ∈ keys, c j ≠ 0
  · obtain ⟨k,h⟩ := winner v U rs nd full keys c vary hom x e
    exact .inr ⟨k,h,fun y => observation v (U y) (pos y) rs keys unique c k
      h.1 h.2.1 (h.2.2 y)⟩
  have z (j) (hj : j ∈ keys) : c j = 0 := Classical.byContradiction fun ne => e ⟨j,hj,ne⟩
  exact .inl ⟨z,fun y => total_zero _ _
    (fun j hj => (term v (U y) (pos y) j (c j) rs).1.mpr (z j hj))⟩

end EH26.Frame
