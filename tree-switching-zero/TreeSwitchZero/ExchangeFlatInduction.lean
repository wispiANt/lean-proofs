module

public import TreeSwitchZero.ExchangeFlat

@[expose] public section


/-! Wu and Yang, Lemma 3.2, equations (6)–(7).
An arbitrary test on top forms can be used after clearing the allowed factors.
This formulation threads the continuation through the induction, so the
coefficients used for the smaller flat apply to every outside summand. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset Primitive.Poly
noncomputable section
variable {ι E R : Type} [AddCommGroup E] [Module ℝ E] [CommRing R]

def space (A : ι → E) (l : List ι) := Submodule.span ℝ (A '' {a | a ∈ l})

def cl [Fintype ι] (A : ι → E) (l : List ι) : Finset ι := by
  classical
  exact univ.filter fun a => A a ∈ space A l

variable {A : ι → E} {l j t : List ι} {a h b : ι}

lemma space_cons (A : ι → E) (a : ι) (l : List ι) :
    space A (a :: l) = Submodule.span ℝ (insert (A a) (A '' {i | i ∈ l})) := by
  rw [space, ← Set.image_insert_eq]
  congr 2
  ext i
  simp

lemma space_le {U : Submodule ℝ E} (f : ∀ i ∈ l, A i ∈ U) : space A l ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact f i hi

lemma member (hi : a ∈ l) : A a ∈ space A l :=
  Submodule.subset_span ⟨a, hi, rfl⟩

lemma outside (hn : A h ∉ space A j) (hj : space A j ≤ space A l)
    (hh : A h ∈ space A l) (ha : A a ∉ space A l) : A h ∉ space A (a :: j) := by
  intro e
  rw [space_cons] at e
  have f := mem_span_insert_exchange e hn
  rw [← space_cons] at f
  exact ha (space_le (l := h :: j) (A := A) (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hh
    · exact hj (member hi)) f)

/-- Signed deletion applied to a scalar-valued test. -/
def del : List ι → (List ι → R) → R
  | [], _ => 0
  | i :: l, f => f l - del l (fun t => f (i :: t))

lemma del_sum {B : Type} (l : List ι) (s : Finset B) (c : B → R) (f : B → List ι → R) :
    del l (fun t => ∑ i ∈ s, c i * f i t) = ∑ i ∈ s, c i * del l (f i) := by
  induction l generalizing f with
  | nil => simp [del]
  | cons a l ih =>
    simp only [del, mul_sub, sum_sub_distrib]
    rw [ih (fun i t => f i (a :: t))]

def act (μ : ι → R) (s : Finset ι) (v : List ι → R) (l : List ι) :=
  ∑ a ∈ s, μ a * v (a :: l)

/-- The determinant identities needed in top degree n. -/
structure Laws (A : ι → E) (n : ℕ) (v : List ι → R) : Prop where
  swap : ∀ (t : List ι) a b l, (t ++ a :: b :: l).length = n →
    v (t ++ a :: b :: l) = -v (t ++ b :: a :: l)
  diag : ∀ (t : List ι) a l, (t ++ a :: a :: l).length = n → v (t ++ a :: a :: l) = 0
  deletion : ∀ (t l : List ι) a, (t ++ l).length = n → A a ∈ space A l →
    v (t ++ l) = del l (fun j => v (t ++ a :: j))

variable {v : List ι → R} {n : ℕ} {μ : ι → R}

lemma Laws.acted (hv : Laws A (n + 1) v) (μ : ι → R) (s : Finset ι) :
    Laws A n (act μ s v) where
  swap t a b l e := by
    unfold Flat.act
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by
      rw [show v (i :: (t ++ a :: b :: l)) = -v (i :: (t ++ b :: a :: l)) from
        hv.swap (i :: t) a b l (by simpa using congrArg Nat.succ e), mul_neg]
  diag t a l e := by
    unfold Flat.act
    exact sum_eq_zero fun i _ => by
      rw [show v (i :: (t ++ a :: a :: l)) = 0 from
        hv.diag (i :: t) a l (by simpa using congrArg Nat.succ e), mul_zero]
  deletion t l a e ha := by
    unfold Flat.act
    rw [del_sum l s μ (fun i j => v (i :: (t ++ a :: j)))]
    exact sum_congr rfl fun i _ => congrArg (μ i * ·)
      (hv.deletion (i :: t) l a (by simpa using congrArg Nat.succ e) ha)

lemma Laws.square (hv : Laws A (l.length + 1 + 1) v) (μ : ι → R) (s : Finset ι) :
    act μ s (act μ s v) l = 0 := by
  simp only [act, mul_sum]
  apply alternating_sum
  · intro i
    rw [show v (i :: i :: l) = 0 from hv.diag [] i l rfl, mul_zero, mul_zero]
  · intro i j
    rw [show v (j :: i :: l) = -v (i :: j :: l) from hv.swap [] j i l rfl]
    ring

variable [Fintype ι]

@[simp] lemma mem_cl : a ∈ cl A l ↔ A a ∈ space A l := by
  classical
  simp [cl]

lemma Laws.weighted (hv : Laws A l.length v) (μ : ι → R) :
    (∑ a ∈ cl A l, μ a) * v l = del l (act μ (cl A l) v) := by
  unfold Flat.act
  rw [sum_mul, del_sum l _ μ (fun i j => v (i :: j))]
  exact sum_congr rfl fun i hi => congrArg (μ i * ·) (hv.deletion [] l i rfl (mem_cl.mp hi))

omit [Fintype ι] in
lemma del_mem (P : AddSubgroup R) (l : List ι) (f : List ι → R)
    (hf : ∀ j, j.length + 1 = l.length → (∀ i ∈ j, i ∈ l) → f j ∈ P) : del l f ∈ P := by
  induction l generalizing f with
  | nil => exact P.zero_mem
  | cons i l ih =>
    rw [del]
    refine P.sub_mem (hf _ rfl (fun _ e => List.mem_cons_of_mem _ e)) (ih _ ?_)
    intro j hj hj'
    apply hf _ (by simp [hj])
    intro a ha
    exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (hj' a))

/-- A test closed under sums, multiplication by parameters and clearing
each admissible factor. No property of the parameter ring is needed. -/
structure Test (μ : ι → R) (h b : ι) (P : AddSubgroup R) : Prop where
  mul : ∀ a z, z ∈ P → μ a * z ∈ P
  clear : ∀ (s : Finset ι), h ∈ s → b ∉ s → ∀ z, (∑ a ∈ s, μ a) * z ∈ P → z ∈ P

/-- Wu–Yang (6), by induction on the length of the generating list. -/
theorem decompose {P : AddSubgroup R} (hp : Test μ h b P)
    (l : List ι) (hv : Laws A l.length v) (hh : A h ∈ space A l) (hb : A b ∉ space A l)
    (hg : ∀ j : List ι, j.length + 1 = l.length → space A j ≤ space A l →
      A h ∉ space A j → act μ (cl A l) v j ∈ P) : v l ∈ P := by
  classical
  induction l using WellFounded.induction (measure (List.length (α := ι))).wf generalizing v with
  | _ l ih =>
    apply hp.clear (cl A l) (mem_cl.mpr hh) (fun h => hb (mem_cl.mp h))
    rw [hv.weighted]
    apply del_mem
    intro j hj hs
    have hle : space A j ≤ space A l := space_le fun i hi => member (hs i hi)
    by_cases he : A h ∈ space A j
    · rw [← hj] at hv
      refine ih j (show j.length < l.length by omega) (hv.acted μ (cl A l)) he (fun e => hb (hle e)) ?_
      intro t ht htj ho
      have sub : cl A j ⊆ cl A l := fun i hi => mem_cl.mpr (hle (mem_cl.mp hi))
      have hzero : act μ (cl A l) (act μ (cl A l) v) t = 0 := by
        rw [← ht] at hv
        exact hv.square _ _
      unfold act at hzero ⊢
      rw [← sum_sdiff sub] at hzero
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hzero)]
      apply P.neg_mem
      apply P.sum_mem
      intro i hi
      obtain ⟨hil,hij⟩ := mem_sdiff.mp hi
      apply hp.mul
      refine hg (i :: t) (by simp [ht,hj]) (space_le ?_) ?_
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact mem_cl.mp hil
        · exact hle (htj (member ha))
      · exact outside ho htj he (fun e => hij (mem_cl.mpr e))
    · exact hg j hj hle he

end
end TreeSwitchZero.Residue.Forms.Flat
