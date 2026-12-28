module

public import Joined.WindowMerge.UniformOrderLaw
public import Joined.WindowMerge.ZeroOrder

@[expose] public section

open Finset
namespace WindowMerge
open scoped InnerProductSpace in
theorem padded_block_projection {n N q d : ℕ} {P : Type*}
    (slot : Fin n × Fin 3 ↪ P) (p e : P ≃ Fin N)
    (rows : Fin q → Window.Row N) (hr : rows ∈ Window.disjointRows N d q)
    (B : Finset (Fin q)) (k : Fin 3) (v : Fin N → ℝ)
    (hk : ∀ i j, e (slot (i,j)) ∈ B.biUnion rows ↔ j = k)
    (σ : Fin n → StartLetters) (x : Fin (n+1) → Fin 3) (hx : ∀ i, σ i k = x i.succ) :
    let u := (WithLp.toLp 2 (fun i => if i ∈ B then (1:ℝ) else 0) : EuclideanSpace ℝ (Fin q))
    let π := e.symm.trans ((permuteMarkedPositions slot σ).trans p)
    let Z := (WithLp.toLp 2 (fun i => Window.score v ((rows i).image π)) : EuclideanSpace ℝ (Fin q))
    let a := (∑ j ∈ B.biUnion rows, v (p (e.symm j)))-(∑ i, v (p (slot (i,k))))
    slotScore (paddedScores slot p v) a x = inner ℝ u Z := by
  intro u π Z a
  let row := fun j : ↥(B.biUnion rows) => e.symm j
  have hi : Function.Injective row := e.symm.injective.comp Subtype.val_injective
  have he (j) (i) (t) (h : row j = slot (i,t)) : t = k := by
    apply (hk i t).mp
    rw [← h]
    simpa [row] using j.property
  have hc (i) : ∃ j, row j = slot (i,k) :=
    ⟨⟨e (slot (i,k)),(hk i k).mpr rfl⟩,e.symm_apply_apply _⟩
  have hm := padded_row_score slot p row k hi he hc v x
  rw [padded_row_read slot p row k he σ x hx,Finset.sum_image (by
    exact (((permuteMarkedPositions slot σ).trans p).injective.comp hi).injOn)] at hm
  have hd : Set.PairwiseDisjoint (↑B) rows :=
    fun i _ j _ hij => (mem_filter.mp hr).2.2 i j hij
  have ha : (∑ j : ↥(B.biUnion rows), v (p (row j))) = ∑ j ∈ B.biUnion rows, v (p (e.symm j)) :=
    Finset.sum_attach _ (fun j => v (p (e.symm j)))
  rw [ha] at hm
  unfold a
  rw [← hm]
  change (∑ j : ↥(B.biUnion rows), v (π j)) = _
  refine (Finset.sum_attach (B.biUnion rows) (fun j => v (π j))).trans ?_
  rw [Finset.sum_biUnion hd]
  simp only [u,Z,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    RCLike.star_def,RCLike.conj_to_real,WithLp.ofLp_toLp,ite_mul,one_mul,zero_mul,
    mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl (fun i _ => (Finset.sum_image π.injective.injOn).symm)
end WindowMerge
