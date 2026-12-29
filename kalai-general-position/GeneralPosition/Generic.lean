module

public import GeneralPosition.Limit
public import GeneralPosition.Continuation
public import GeneralPosition.Assignments

@[expose] public section

/-! Generic completion of a stack by columns supported in assigned blocks.
J marks the free columns. The stack uses the remaining coordinates.
The parameters of an unused vector on J are ignored. -/
open Matrix Function Set
namespace Cascade.Generic
noncomputable section
variable {I B L : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
  (J : Finset I) (block : I → B)

abbrev Params (I L : Type) := (I → I → ℝ) × (L → I → ℝ)

def offer (p : Params I L) (l : L) (b : B) (i : I) : ℝ :=
  if block i = b then ∑ j ∈ Jᶜ, p.2 l j * p.1 i j else 0

def matrix (lab : I → L) (p : Params I L) (a : ↥J → B) :=
  Degree.assign J (Matrix.of p.1) (fun i => offer J block p (lab i)) a

theorem balanced [Fintype B] [Nonempty B] (lab : I → L) (p : Params I L) :
    Degree.Balanced J (matrix J block lab p) := by
  apply Degree.assignments_balanced
  intro i _
  refine ⟨fun j => if j ∈ J then 0 else p.2 (lab i) j,fun j hj => ite_eq_left hj,?_⟩
  funext u
  simp [Finset.sum_apply,offer,ite_mul]
  rw [← Finset.sum_add_sum_compl J (fun j => if j ∈ J then 0 else p.2 (lab i) j * p.1 u j),
    Finset.sum_eq_zero (s := J) (fun j hj => by simp [hj]), zero_add]
  exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]

theorem polynomial (lab : I → L) (a : ↥J → B) :
    LinePoly (fun p => (matrix J block lab p a).det) := by
  apply LinePoly.det
  intro i j
  by_cases hj : j ∈ J
  · simp only [matrix,Degree.assign,Matrix.of_apply,dite_eq_left hj,offer]
    split
    · apply LinePoly.sum
      intro k x y
      refine ⟨(Polynomial.C (x.2 (lab j) k) + Polynomial.X * Polynomial.C (y.2 (lab j) k)) *
        (Polynomial.C (x.1 i k) + Polynomial.X * Polynomial.C (y.1 i k)),fun t => ?_⟩
      simp
      ring
    exact LinePoly.const _
  simp only [matrix,Degree.assign,Matrix.of_apply,dite_eq_right hj]
  intro x y
  exact ⟨Polynomial.C (x.1 i j) + Polynomial.X * Polynomial.C (y.1 i j),
    by simp; exact fun t => mul_comm _ _⟩

def fill (σ : Equiv.Perm I) (F : I → I → ℝ) : Degree.Mat I :=
  Matrix.of fun i j => if j ∈ J then (if i = σ j then 1 else 0) else F i j

theorem fill_poly (σ : Equiv.Perm I) :
    LinePoly (fun F => (fill J σ F).det) := by
  apply LinePoly.det
  intro i j
  simp only [fill,Matrix.of_apply]
  split
  · exact LinePoly.const _
  intro x y
  exact ⟨Polynomial.C (x i j) + Polynomial.X * Polynomial.C (y i j),
    by simp; exact fun t => mul_comm _ _⟩

theorem fill_ne (σ : Equiv.Perm I) : ∃ F, (fill J σ F).det ≠ 0 := by
  refine ⟨fun i j => if i = σ j then 1 else 0,?_⟩
  have he : fill J σ (fun i j => if i = σ j then 1 else 0) =
      (1 : Degree.Mat I).submatrix id σ := by ext; simp [fill,Matrix.one_apply]
  rw [he, Matrix.det_permute', Matrix.det_one,mul_one]
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

theorem exists_stack : ∃ F, ∀ σ : Equiv.Perm I, (fill J σ F).det ≠ 0 := by
  have h := LinePoly.simultaneous _ (fill_poly J) (fill_ne J)
  exact h.nonempty

omit [DecidableEq B] in
/-- If the complement of a block can hold all dummy columns, every
prescribed vector on that block can be supplied by the stack. -/
theorem hit (F : I → I → ℝ) (hF : ∀ σ, (fill J σ F).det ≠ 0) (b : B)
    (τ : Equiv.Perm I) (ht : ∀ j ∈ J, block (τ j) ≠ b) (y : I → ℝ) :
    ∃ w : I → ℝ, ∀ i, block i = b → ∑ j ∈ Jᶜ, w j * F i j = y i := by
  let N := fill J τ F
  let w := N⁻¹ *ᵥ y
  have he : N *ᵥ w = y := by
    rw [show w = N⁻¹ *ᵥ y by rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hF τ)),one_mulVec]
  refine ⟨w,fun i hi => ?_⟩
  apply Eq.trans _ (congrFun he i)
  change _ = ∑ j, N i j * w j
  rw [← Finset.sum_add_sum_compl J (fun j => N i j * w j)]
  have hz : ∑ j ∈ J, N i j * w j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : i ≠ τ j := fun h => ht j hj (h ▸ hi)
    simp [N,fill,hj,hne]
  rw [hz,zero_add]
  exact Finset.sum_congr rfl fun j hj => by simp [N,fill,Finset.mem_compl.mp hj,mul_comm]

theorem completion (lab : I → L) (hl : InjOn lab ↑J)
    (room : ∀ b, ∃ τ : Equiv.Perm I, ∀ j ∈ J, block (τ j) ≠ b)
    (a : ↥J → B) (σ : Equiv.Perm I) (hs : ∀ j : ↥J, block (σ j.val) = a j) :
    ∃ p, (matrix J block lab p a).det ≠ 0 := by
  classical
  obtain ⟨F,hF⟩ := exists_stack J
  have he (j : ↥J) : ∃ w : I → ℝ, ∀ i, block i = a j →
      ∑ k ∈ Jᶜ, w k * F i k = if i = σ j.val then 1 else 0 := by
    obtain ⟨τ,ht⟩ := room (a j)
    exact hit J block F hF (a j) τ ht _
  choose w hw using he
  let g := fun j : ↥J => lab j.val
  have hg : Injective g := fun j k h => Subtype.ext (hl j.property k.property h)
  let v := Function.extend g w (fun _ => 0)
  refine ⟨(F,v),?_⟩
  suffices matrix J block lab (F,v) a = fill J σ F by rw [this]; exact hF σ
  ext i j
  by_cases hj : j ∈ J
  · have hv : v (lab j) = w ⟨j,hj⟩ := hg.extend_apply w _ ⟨j,hj⟩
    simp only [matrix,Degree.assign,Matrix.of_apply,dite_eq_left hj,offer,fill,
      ite_eq_left hj,hv]
    split
    · exact hw _ i ‹_›
    rename_i hn
    have hne : i ≠ σ j := fun h => hn (h ▸ hs ⟨j,hj⟩)
    simp [hne]
  simp [matrix,Degree.assign,fill,hj]

omit [DecidableEq B] in
theorem extend_slots (e : ↥J → I) (he : Injective e) :
    ∃ σ : Equiv.Perm I, ∀ j : ↥J, σ j.val = e j := by
  let f := fun i => if h : i ∈ J then e ⟨i,h⟩ else i
  have hi : InjOn f ↑J := by
    intro i hi j hj h
    change i ∈ J at hi
    change j ∈ J at hj
    have hh : e ⟨i,hi⟩ = e ⟨j,hj⟩ := by simpa only [f,dite_eq_left hi,dite_eq_left hj] using h
    exact congrArg Subtype.val (he hh)
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq Finset.card_univ.symm
    (Finset.subset_univ _) hi
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i)),fun j => (hg j.val j.property).trans
    (by simp [f,j.property])⟩

theorem room_of_size (b : B) (h : Fintype.card {i // block i = b} ≤ Jᶜ.card) :
    ∃ τ : Equiv.Perm I, ∀ j ∈ J, block (τ j) ≠ b := by
  have hc : Fintype.card ↥J ≤ Fintype.card {i // block i ≠ b} := by
    rw [Fintype.card_coe]
    have he := Fintype.card_subtype_compl (fun i => block i = b)
    rw [Finset.card_compl] at h
    change _ ≤ Fintype.card {i // ¬ block i = b}
    rw [he]
    have hl := Finset.card_le_univ J
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨τ,hτ⟩ := extend_slots J (fun j => (e j).val) (Subtype.val_injective.comp e.injective)
  exact ⟨τ,fun j hj => by rw [hτ ⟨j,hj⟩]; exact (e ⟨j,hj⟩).property⟩

theorem slots_of_size (a : ↥J → B)
    (h : ∀ b, Fintype.card {j // a j = b} ≤ Fintype.card {i // block i = b}) :
    ∃ σ : Equiv.Perm I, ∀ j : ↥J, block (σ j.val) = a j := by
  let e := fun b => Classical.choice (Function.Embedding.nonempty_of_card_le (h b))
  let g := fun j : ↥J => (e (a j) ⟨j,rfl⟩).val
  have hg (j) : block (g j) = a j := (e (a j) ⟨j,rfl⟩).property
  have he : Injective g := by
    intro i j hij
    have hh : a i = a j := (hg i).symm.trans ((congrArg block hij).trans (hg j))
    have he' : ∀ b (hi : a i = b), g i = (e b ⟨i,hi⟩).val := by
      rintro _ rfl
      rfl
    rw [he' _ hh] at hij
    exact congrArg Subtype.val ((e (a j)).injective (Subtype.ext hij))
  obtain ⟨σ,hσ⟩ := extend_slots J g he
  exact ⟨σ,fun j => by rw [hσ]; exact hg j⟩

variable [Fintype B] [Fintype L]

def admissible (a : ↥J → B) : Prop :=
  ∀ b, Fintype.card {j // a j = b} ≤ Fintype.card {i // block i = b}

def Complete (p : Params I L) : Prop :=
  ∀ lab : I → L, InjOn lab ↑J → ∀ a : ↥J → B, admissible J block a →
    (matrix J block lab p a).det ≠ 0

/-- All assignments within the row capacities are bases, simultaneously
for all injections of the free columns into the label set. -/
theorem dense_complete (h : ∀ b, Fintype.card {i // block i = b} ≤ Jᶜ.card) :
    Dense {p : Params I L | Complete J block p} := by
  classical
  let T := {l : I → L // InjOn l ↑J} × {a : ↥J → B // admissible J block a}
  let v := fun (t : T) (p : Params I L) => (matrix J block t.1.val p t.2.val).det
  have hn (t : T) : ∃ p, v t p ≠ 0 := by
    obtain ⟨σ,hσ⟩ := slots_of_size J block _ t.2.property
    exact completion J block _ t.1.property (fun b => room_of_size J block b (h b)) _ σ hσ
  apply (LinePoly.simultaneous v (fun _ => polynomial J block _ _) hn).mono
  intro p hp lab hl a ha
  exact hp (⟨lab,hl⟩,⟨a,ha⟩)

omit [Fintype B] [Fintype L] in
theorem Complete.basis {p : Params I L} (hp : Complete J block p)
    (lab : I → L) (hl : InjOn lab ↑J) :
    (matrix J block lab p (fun j => block j.val)).det ≠ 0 := by
  apply hp lab hl
  intro b
  exact Fintype.card_le_of_injective (fun j => ⟨j.val.val,j.property⟩)
    (fun i j he => by apply Subtype.ext; apply Subtype.ext; exact congrArg (fun z : {i // block i = b} => z.val) he)

omit [Fintype L] in
theorem Complete.cover [Nonempty B] {p : Params I L} (hp : Complete J block p)
    (lab : I → L) (hl : InjOn lab ↑J) (z : I → ℝ) :
    ∃ a, (matrix J block lab p a).det ≠ 0 ∧
      ∀ i ∈ J, 0 ≤ Degree.coord (matrix J block lab p a) i z :=
  Degree.exists_cover J (balanced J block lab p) _ (hp.basis J block lab hl) z

end
end Cascade.Generic
