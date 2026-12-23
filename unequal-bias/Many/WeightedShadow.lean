module

-- Trimmed copy for the unequal-bias theorem: the common-rate comparison removed.
-- Adapted from EF.WeightedShadow (Apache-2.0). Use local EF.Right.
public import Many.Layers

@[expose] public section

open Finset EMC
noncomputable section
namespace EF.Weighted
open ThreeWise (count degree layer_right total_degree count_le bin)
variable {n k d : ℕ} {q : ℝ} {E : Family n} {p : Fin n}

def deg (q : ℝ) (E : Family n) (p : Fin n) := weight q (E.filter fun A => p ∈ A)

def rel (q : ℝ) (E : Family n) (k : ℕ) := weight q E / S q n k

theorem rel_nn (hq : 0 < q) (E : Family n) (k : ℕ) : 0 ≤ rel q E k :=
  div_nonneg (nonneg hq _) (S_pos hq _ _).le

theorem deg_last (q : ℝ) (F : Family (n+1)) : deg q F (Fin.last n) = q*weight q (present F) := by
  have e : F.filter (fun A => Fin.last n ∈ A) = (present F).image withLast := by
    ext A
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨ha,hp⟩
      obtain ⟨B,rfl|rfl⟩ := split_set A
      · exact (last_out B hp).elim
      exact ⟨B,mem_present.mpr ha,rfl⟩
    rintro ⟨B,hb,rfl⟩
    exact ⟨mem_present.mp hb,mem_insert_self _ _⟩
  unfold deg weight
  rw [e,sum_image withLast_inj.injOn,mul_sum]
  simp [withLast,card_insert_of_notMem (last_out _),pow_succ',show ∀ A : PointSet n,
    (liftSet A).card = A.card from fun A => card_map _]

theorem layers (q : ℝ) (E : Family n) (h : n ≤ k) :
    weight q E = ∑ i ∈ range (k+1), (count E i:ℝ)*q^i := by
  let L := fun i => layer i univ ∩ E
  have eq : E = (range (k+1)).biUnion L := by
    ext X
    rw [mem_biUnion]
    refine ⟨fun hx => ⟨X.card,mem_range.mpr (by have := card_finset_fin_le X; omega),
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hx⟩⟩,
      fun ⟨_,_,hi⟩ => (mem_inter.mp hi).2⟩
  unfold weight
  conv_lhs => rw [eq]
  rw [sum_biUnion (fun i _ j _ hij => disjoint_left.mpr fun X hi hj =>
    hij ((mem_powersetCard.mp (mem_inter.mp hi).1).2.symm.trans
      (mem_powersetCard.mp (mem_inter.mp hj).1).2))]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ _X ∈ L i, q^i
  · exact sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp (mem_inter.mp hx).1).2]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem deg_layers (q : ℝ) (E : Family n) (p : Fin n) (hk : n ≤ k) :
    deg q E p = ∑ i ∈ range (k+1), (degree (layer i univ ∩ E) p:ℝ)*q^i := by
  unfold deg
  rw [layers _ _ hk]
  refine sum_congr rfl fun i _ => ?_
  unfold degree count
  congr 3
  ext
  simp [and_assoc]

end EF.Weighted
