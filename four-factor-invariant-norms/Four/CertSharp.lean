module

public import Four.CertCancel

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n]

/-- Move the two factors by a common affine permutation. -/
def label (A : Autos n r) (a : Fin r) (i : Fin n) (l : Local) : Local :=
  let f := fun j => (shift i (A.act a (Autos.index n j))).val
  match l with
  | .id => .id
  | .b j => .b (f j)
  | .h j => .h (f j)
  | .u j => .u (f j)
  | .v j => .v (f j)
  | .k j => .k (f j)
  | .w j => .w (f j)

def supports (A : Autos n r) (bs : List Block) (x y : Local) :=
  ∃ g ∈ bs, one ∈ g.basis ∧ ∃ a i,
    (label A a i g.left = x ∧ label A a i g.right = y) ∨
    (label A a i g.left = y ∧ label A a i g.right = x)

instance (A : Autos n r) (bs : List Block) (x y : Local) :
    Decidable (supports A bs x y) := by unfold supports; infer_instance

def enough (A : Autos n r) (bs : List Block) :=
  ∀ i j : Fin n, i ≠ j →
    supports A bs (.v i.val) (.v i.val) ∧
    supports A bs (.u i.val) (.b j.val) ∧ supports A bs (.u i.val) (.h j.val)

instance (A : Autos n r) (bs : List Block) : Decidable (enough A bs) := by
  unfold enough; infer_instance

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
variable (A : Autos n r) (s : Fin n → Slot m ℂ 1)

lemma eval_label (a : Fin r) (i : Fin n) (l : Local) :
    eval (A.family s a i) (localPoly l) =
      eval (fun j => s (Autos.index n j)) (localPoly (label A a i l)) := by
  cases l <;>
    simp only [label,localPoly,eval_one,eval_b,eval_h,eval_u,eval_v,eval_X,eval_D,eval_sub,
      Autos.family,Autos.index_val]

lemma supports_zero (h : A.Valid) {bs : List Block} (hg : bs.all Block.ok = true)
    (e : A.avg s (combine A bs) = 0) {x y : Local} (w : supports A bs x y) :
    eval (fun j => s (Autos.index n j)) (localPoly y) *
    eval (fun j => s (Autos.index n j)) (localPoly x) = 0 := by
  obtain ⟨g,hb,hx,a,i,hxy⟩ := w
  have z := (combine_nn A s h hg).2 e g hb a i one hx
  rw [eval_one,Matrix.mul_one,eval_label,eval_label] at z
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z
  · simpa only [conjTranspose_mul,herm (local_pos _ _),conjTranspose_zero] using
      congrArg conjTranspose z

theorem sharp_of_cancel (h : A.Valid) (hn : 4 ≤ n) {bs : List Block} {d : ℤ}
    (hg : bs.all Block.ok = true) (cancel : residual A d bs = [])
    (wit : enough A bs) : Sharp m n T := by
  intro s e i j ne
  have a := identity A s h hn cancel
  rw [e,sub_self,mul_zero] at a
  have z : A.avg s (combine A bs) = 0 := (mul_eq_zero.mp a.symm).resolve_left (by norm_num)
  obtain ⟨v,b,g⟩ := wit i j ne
  have hv := supports_zero A s h hg z v
  have hb := supports_zero A s h hg z b
  have hh := supports_zero A s h hg z g
  simp only [localPoly,eval_b,eval_h,eval_u,eval_v,Autos.index_val] at hv hb hh
  exact ⟨conjTranspose_mul_self_eq_zero.mp (by rw [Slot.adjv]; exact hv),
    by rw [Slot.X,Matrix.add_mul,hb,hh,add_zero]⟩

end
end UI4.Small.Cert
