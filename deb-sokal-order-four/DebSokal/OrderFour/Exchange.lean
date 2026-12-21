module

public import DebSokal.OrderThree.Minors

/-!
# Exchange of three-row minors

Fix four columns and use the first three for the auxiliary minors. Expansion along the
last column and the exchange relation among three-row minors prepare the identities for
inserting a missing row.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Join
open Triangles
variable (M : Array2) (j : Fin 4 → ℕ)

def tri (a b c : ℕ) := Triangles.det M ![a,b,c] (fun i : Fin 3 => j i.castSucc)
def quad (a b c d : ℕ) := Triangles.det M ![a,b,c,d] j

lemma expand (a b c d : ℕ) :
    quad M j a b c d =
      -M a (j 3) * tri M j b c d + M b (j 3) * tri M j a c d -
      M c (j 3) * tri M j a b d + M d (j 3) * tri M j a b c := by
  unfold quad Triangles.det
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Fin.val_zero,Fin.val_succ,Fin.val_last,Fin.succAbove_last,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  have h (i : Fin 4) (x y z : ℕ) (e : ∀ k : Fin 3, ![a,b,c,d] (i.succAbove k) = ![x,y,z] k) :
      ((Matrix.of fun r s => M (![a,b,c,d] r) (j s)).submatrix i.succAbove
        (Fin.castSucc : Fin 3 → Fin 4)).det = tri M j x y z := by
    unfold tri Triangles.det
    congr 1
    ext u v
    simp [Matrix.submatrix,e]
  rw [h 0 b c d (by simp only [Fin.forall_fin_succ];exact ⟨rfl,rfl,rfl,fun i => i.elim0⟩),
      h (Fin.succ 0) a c d (by simp only [Fin.forall_fin_succ];exact ⟨rfl,rfl,rfl,fun i => i.elim0⟩),
      h (Fin.succ (Fin.succ 0)) a b d (by simp only [Fin.forall_fin_succ];exact ⟨rfl,rfl,rfl,fun i => i.elim0⟩),
      h (Fin.succ (Fin.succ (Fin.succ 0))) a b c (by simp only [Fin.forall_fin_succ];exact ⟨rfl,rfl,rfl,fun i => i.elim0⟩)]
  rw [show Fin.last 3 = 3 by rfl]
  ring

lemma display (a b c : ℕ) :
    tri M j a b c =
      M a (j 0)*M b (j 1)*M c (j 2) - M a (j 0)*M b (j 2)*M c (j 1) -
      M a (j 1)*M b (j 0)*M c (j 2) + M a (j 1)*M b (j 2)*M c (j 0) +
      M a (j 2)*M b (j 0)*M c (j 1) - M a (j 2)*M b (j 1)*M c (j 0) := by
  rw [tri,Triangles.det,Matrix.det_fin_three];rfl

set_option maxHeartbeats 2000000 in
lemma exchange (a b c d e : ℕ) :
    tri M j a b c * tri M j b d e - tri M j a b d * tri M j b c e +
      tri M j a b e * tri M j b c d = 0 := by
  simp only [display]
  ring

lemma flip (a b c : ℕ) : tri M j a b c = -tri M j b a c := by
  simp only [display];ring
lemma turn (a b c : ℕ) : tri M j a b c = -tri M j a c b := by
  simp only [display];ring

end DebSokal.Join
