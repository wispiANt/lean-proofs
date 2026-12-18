module

public import Nikiforov.CloneSupport
public import Nikiforov.Graph

@[expose] public section
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace Nikiforov.Cloning
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

def pick (u v : Fin n) : M :=
  of fun i j => if i = Function.update id v u j then 1 else 0

def delta (u v : Fin n) : M :=
  diagonal (fun i => if i=u then 1 else 0) - diagonal (fun i => if i=v then 1 else 0)

theorem pick_mass (u v : Fin n) : pick u v * (pick u v)ᵀ = 1 + delta u v := by
  ext i j
  let f := fun k : Fin n => (if i=k then (1:ℝ) else 0)*(if j=k then 1 else 0)
  have h : ∑ k, f k = (1:M) i j := by simp [f, Matrix.one_apply]
  rw [Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ v)]
  have he : ∑ k ∈ univ.erase v, pick u v i k * (pick u v)ᵀ k j =
      ∑ k ∈ univ.erase v, f k := sum_congr rfl fun k hk => by
    simp [pick,f,Function.update_of_ne (mem_erase.mp hk).1]
  rw [he, sum_erase_eq_sub (mem_univ v), h]
  simp only [pick, Matrix.of_apply, Function.update_self, transpose_apply, delta, Matrix.add_apply,
    Matrix.sub_apply, diagonal_apply, f]
  by_cases hij : i = j
  · subst j; split_ifs <;> first | contradiction | ring1
  split_ifs <;> first | ring1 | grind

theorem pick_result (G : SimpleGraph (Fin n)) (u v : Fin n) [DecidableRel (G.replaceVertex u v).Adj] :
    (pick u v)ᵀ * G.adjMatrix ℝ * pick u v = (G.replaceVertex u v).adjMatrix ℝ := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,pick,of_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq',mem_univ,ite_true]
  simp only [adjMatrix_apply,replaceVertex,Function.update_apply,id_eq]
  split_ifs <;> simp_all

theorem independent (G : SimpleGraph (Fin n)) {u v : Fin n} (h : ¬ G.Adj u v) :
    delta u v * G.adjMatrix ℝ * delta u v = 0 := by
  ext i j
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    Matrix.zero_apply]
  have hv := (G.adj_comm _ _).not.mp h
  split_ifs <;> subst_vars <;> simp_all [adjMatrix_apply]

theorem distinct (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (hu : G.Adj u w) (hv : ¬ G.Adj v w) :
    G.adjMatrix ℝ * delta u v * G.adjMatrix ℝ ≠ 0 := by
  intro he
  have h := congrArg (fun A : M => A w w) he
  have hv' := (G.adj_comm _ _).not.mp hv
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply] at h
  simp only [Matrix.mul_apply (N := G.adjMatrix ℝ)] at h
  simp only [mul_diagonal,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  simp [adjMatrix_apply,hu,hu.symm,hv,hv'] at h

theorem clone {p : ℝ} (hp : 3 ≤ p) : CloneStep n p := by
  intro G u v h
  rintro ⟨w,hu,hv⟩
  let : DecidableRel (G.replaceVertex u v).Adj := fun i j => Classical.propDecidable _
  let : DecidableRel (G.replaceVertex v u).Adj := fun i j => Classical.propDecidable _
  let A := G.adjMatrix ℝ
  let P := basis (G.isHermitian_adjMatrix ℝ)
  let D := delta u v
  have hs : Dᵀ = D := by simp [D,delta]
  have hd : delta v u = -D := by simp [D,delta]
  have hn := distinct G hu hv
  have hn' : A * delta v u * A ≠ 0 := by
    rw [hd,mul_neg,neg_mul,ne_eq,neg_eq_zero]
    exact hn
  have hg : 1 ≤ p-2 := by linarith
  have hx := support (G.isHermitian_adjMatrix ℝ) ((G.replaceVertex u v).isHermitian_adjMatrix ℝ)
    (pick_mass u v) (pick_result G u v) hs (independent G h) hn hg
  have hy := support (G.isHermitian_adjMatrix ℝ) ((G.replaceVertex v u).isHermitian_adjMatrix ℝ)
    (pick_mass v u) (pick_result G v u) (by rw [hd,transpose_neg,hs])
    (independent G ((G.adj_comm _ _).not.mp h)) hn' hg
  unfold tangent at hx hy
  rw [sub_add_cancel] at hx hy
  rw [hd, mul_neg, neg_mul] at hy
  let X := (G.isHermitian_adjMatrix ℝ).eigenvalues
  let Z := Pᵀ*D*P
  have heq : (∑ i, |X i|^p * (1+p*Z i i)) + (∑ i, |X i|^p * (1+p*(-Z) i i)) =
      2 * energy p G := by
    rw [← sum_add_distrib,energy,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.neg_apply]
    unfold X
    ring
  change (∑ i, |X i|^p * (1+p*Z i i)) < energy p (G.replaceVertex u v) at hx
  change (∑ i, |X i|^p * (1+p*(-Z) i i)) < energy p (G.replaceVertex v u) at hy
  by_contra! hh
  linarith only [heq,hx,hy,hh.1,hh.2]

end Nikiforov.Cloning
