module
public import OneSymbol.Interpolation
public import OneSymbol.Ideal

@[expose] public noncomputable section
namespace OneSymbol
open Finset MvPolynomial

abbrev RF (n l : ℕ) := RatFun (Fin n × Fin l)
variable {n k l : ℕ} {F : Finset (Fin n → Fin k)}

def value (i : Fin n) : Option (Option (Fin l)) → RF n l
  | none => 0
  | some none => 1
  | some (some a) => embed _ (X (i,a))

def generic (e : Letters k l) : Tests n k (RF n l) := fun i a => value i (e a)

theorem generic_anchored (e : Letters k l) : Anchored e (generic (n := n) e) := by
  intro i
  simp [generic,value]

@[simp] theorem diff_one (t : Fin n × Fin l) : diff t 1 = 0 := by
  simpa using diff_embed t 1

theorem diff_generic (e : Letters k l) (i j : Fin n) (b : Fin l) (a : Fin k) :
    diff (i,b) (generic e j a) = if j = i then mark e b a else 0 := by
  unfold generic mark
  rcases h : e a with _ | (_ | c) <;> simp [value, ite_and]

theorem diff_fixed (t : Fin n × Fin l) (e : Letters k l) (a : Fin k) (j : Fin l) :
    diff t (mark e j a) = 0 := by
  unfold mark
  split <;> simp

theorem diff_prod_zero (t : Fin n × Fin l) (V : Finset (Fin n)) (f : Fin n → RF n l)
    (h : ∀ i ∈ V, diff t (f i) = 0) : diff t (∏ i ∈ V, f i) = 0 := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [prod_insert hi, diff_mul, h i (mem_insert_self _ _),
      ih (fun j hj => h j (mem_insert_of_mem hj))]
    simp

def test (e : Letters k l) (A : Finset (Fin n)) (u : Fin n → Fin l) :=
  marked e (generic e) A u

theorem diff_test_prod (e : Letters k l) (A V : Finset (Fin n)) (u : Fin n → Fin l)
    (x : Fin n → Fin k) (i : Fin n) (b : Fin l) :
    diff (i,b) (∏ j ∈ V, test e A u j (x j)) =
      if i ∈ V ∧ i ∉ A then ∏ j ∈ V, test e (insert i A) (Function.update u i b) j (x j)
      else 0 := by
  have hz (j : Fin n) (h : j ≠ i ∨ j ∈ A) : diff (i,b) (test e A u j (x j)) = 0 := by
    unfold test marked
    split
    · exact diff_fixed _ _ _ _
    next hn => simp [diff_generic, h.resolve_right hn]
  split
  next h =>
    rw [← prod_erase_mul V _ h.1, diff_mul,
      diff_prod_zero _ _ _ (fun j hj => hz j (.inl (mem_erase.mp hj).1)), zero_mul, zero_add,
      ← prod_erase_mul V (fun j => test e (insert i A) (Function.update u i b) j (x j)) h.1]
    congr 1
    · apply prod_congr rfl
      intro j hj
      simp [test,marked,(mem_erase.mp hj).1]
    · simp [test,marked,h.2,diff_generic]
  next h =>
    apply diff_prod_zero
    intro j hj
    apply hz
    by_cases he : j = i
    · subst j
      exact .inr (by by_contra hn; exact h ⟨hj,hn⟩)
    · exact .inl he

theorem test_step (e : Letters k l) (A V : Finset (Fin n)) (u : Fin n → Fin l)
    (w : F → RF n l) (i : Fin n) (b : Fin l)
    (h : moment w V (test e A u) = 0) :
    moment (diff (i,b) ∘ w) V (test e A u) =
      if i ∈ V ∧ i ∉ A then
        -moment w V (test e (insert i A) (Function.update u i b)) else 0 := by
  have he := diff_kernel (i,b) (fun x : F => ∏ j ∈ V, test e A u j (x.val j)) w h
  have hn : moment (diff (i,b) ∘ w) V (test e A u) =
      - ∑ x : F, diff (i,b) (∏ j ∈ V, test e A u j (x.val j)) * w x := by
    rw [he, neg_neg]
    rfl
  rw [hn]
  split <;> rename_i ht <;> simp [diff_test_prod, ht, moment]

def Before (e : Letters k l) (d r : ℕ) (w : F → RF n l) :=
  ∀ V : Finset (Fin n), ∀ A : Finset (Fin n), ∀ u,
    V.card < d ∨ (V.card = d ∧ A.card < r) → moment w V (test e A u) = 0

theorem before_low [NeZero l] (e : Letters k l) {d r : ℕ} {w : F → RF n l}
    (h : Before e d r w) : Low d w := by
  intro V hV z
  apply complete_tests e (generic_anchored e)
  intro U hu A _ u
  exact h U A u (.inl ((card_le_card hu).trans_lt hV))

theorem before_diff (e : Letters k l) {d r : ℕ} {w : F → RF n l} (h : Before e d (r+1) w)
    (i : Fin n) (b : Fin l) : Before e d r (diff (i,b) ∘ w) := by
  intro V A u hA
  have := card_insert_le i A
  rw [test_step _ _ _ _ _ _ _ (h V A u (by omega))]
  split
  · rw [h _ _ _ (by omega), neg_zero]
  · rfl

end OneSymbol
