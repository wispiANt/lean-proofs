module
public import ExtentGap.Rank
noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap
variable {ι : Type} {j : ℕ}
def pad0 (x : Bits j) : Bits (j+1) := Fin.cons false x
theorem pad_aff : AffineMap (pad0 (j := j)) := by
  intro x y z
  funext i
  cases i using Fin.cases <;> simp [pad0,add]
theorem peel (q : Bits (j+1) → Bool) (x : Bits (j+1)) :
    letter (q x) = letter (q (pad0 (Fin.tail x))) +
      letter (x 0) * letter (diff (bit 0) q (pad0 (Fin.tail x))) := by
  have e : x = if x 0 then add (pad0 (Fin.tail x)) (bit 0) else pad0 (Fin.tail x) := by
    funext i
    split <;> cases i using Fin.cases <;> simp_all [pad0,add,bit,Fin.tail]
  conv => lhs; rw [e]
  unfold diff
  cases x 0 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> cases q (pad0 (Fin.tail x)) <;>
    cases q (add (pad0 (Fin.tail x)) (bit 0)) <;> decide

theorem eval_const (X : ι → Bits j) (b : Bool) : (fun _ => letter b) ∈ coords X := by
  cases b
  · exact (coords X).zero_mem
  · exact coord_one X

theorem eval_aff (X : ι → Bits j) {l} (hl : AffineBit l) :
    (fun i => letter (l (X i))) ∈ coords X := by
  induction j with
  | zero =>
    convert eval_const X (l origin) using 1
    exact funext fun i => congrArg (letter ∘ l) (Subsingleton.elim (X i) origin)
  | succ j ih =>
    have h : AffineBit (l ∘ pad0) := fun x y z => by simp only [Function.comp_apply,pad_aff _ _ _,hl _ _ _]
    have a := coords_cut_le X (ih (cut X) h)
    have b := (coords X).smul_mem (letter (l origin ^^ l (bit 0))) (coord_col X 0)
    convert (coords X).add_mem a b using 1
    funext i
    rw [peel l,hl.deriv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl

theorem eval_quad (X : ι → Bits j) {q} (hq : Quadratic q) :
    (fun i => letter (q (X i))) ∈ squares X := by
  induction j with
  | zero =>
    have h := Submodule.mul_mem_mul (coord_one X) (eval_const X (q origin))
    rw [one_mul] at h
    convert h using 1
    · rfl
    exact funext fun i => congrArg (letter ∘ q) (Subsingleton.elim (X i) origin)
  | succ j ih =>
    have h : AffineBit (diff (bit 0) q ∘ pad0) := by
      intro x y z
      simp only [Function.comp_apply,pad_aff _ _ _,second_zero_affine (hq (bit 0)) _ _ _]
    have a := square_cut_le X (ih (cut X) (quadratic_on hq pad_aff))
    have b := cross_mem X (eval_aff (cut X) h)
    convert (squares X).add_mem a b using 1
    exact funext fun i => peel q (X i)

theorem low_qr [Fintype ι] (X : ι → Bits j) : Low (qr X) X := by
  intro I hs
  apply info_le (A := squares X)
  intro g
  obtain ⟨q,hq,he⟩ := hs fun i => decide (g i = 1)
  refine ⟨_,eval_quad X hq,fun i hi => ?_⟩
  rw [he i hi]
  rcases two_values (g i) with h|h <;> simp [letter,h]

theorem qr_shatter [Fintype ι] (X : ι → Bits j) :
    ∃ I, Shattered X I ∧ I.card = qr X := by
  obtain ⟨I,h,_,e⟩ := info_basis (squares X)
  refine ⟨I,?_,e⟩
  intro g
  obtain ⟨w,hw,he⟩ := h fun i => letter (g i)
  obtain ⟨q,hq,rfl⟩ := from_squares X hw
  refine ⟨q,hq,fun i hi => ?_⟩
  have hh := he i hi
  change letter (q (X i)) = letter (g i) at hh
  revert hh
  cases q (X i) <;> cases g i <;> decide

theorem qr_rows [Fintype ι] (X : ι → Bits j) (R : Finset ι) :
    qr (fun i : R => X i) ≤ dim ((squares X).map (project R)) := by
  apply Submodule.finrank_mono
  intro w hw
  obtain ⟨q,hq,rfl⟩ := from_squares _ hw
  exact ⟨_,eval_quad X hq,rfl⟩
end ExtentGap
