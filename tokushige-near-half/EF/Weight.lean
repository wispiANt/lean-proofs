module

public import EF.Caps
public import EF.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! The block decomposition adapts ThreeWise.Constructions.card_ball to a rank weight. -/
open Finset
namespace EF
variable {n r t l : ℕ} {C X : PointSet n} {a : ℕ}
variable {R : Type} [CommSemiring R]

def weight (w : R) (F : Family n) := ∑ X ∈ F, w^X.card

@[simp] theorem weight_one (F : Family n) : weight (1 : ℕ) F = F.card := by
  simp [weight]

private def low (C : Finset (Fin n)) (a : ℕ) :=
  (range (a+1)).biUnion fun j => C.powersetCard j

private theorem mem_low : X ∈ low C a ↔ X ⊆ C ∧ X.card ≤ a := by
  simp only [low,mem_biUnion,mem_range,mem_powersetCard]
  exact ⟨fun ⟨_,h,d,e⟩ => ⟨d,by omega⟩,fun ⟨d,h⟩ => ⟨_,Nat.lt_succ_iff.mpr h,d,rfl⟩⟩

private theorem weight_low (w : R) (C : PointSet n) (a : ℕ) :
    weight w (low C a) = S w C.card a := by
  unfold weight low S
  rw [sum_biUnion (fun i _ j _ h => pairwise_disjoint_powersetCard C h)]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _X ∈ C.powersetCard i, w^i :=
      sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]
    _ = _ := by simp

theorem weight_ball (w : R) (C : PointSet n) (a : ℕ) :
    weight w (ball C a) = (1+w)^(n-C.card) * S w C.card a := by
  have free : weight w Cᶜ.powerset = (1+w)^(n-C.card) := by
    simpa [weight,card_compl,add_comm] using sum_pow_mul_eq_add_pow w 1 Cᶜ
  rw [← weight_low, ← free]
  unfold weight
  rw [sum_mul_sum]
  rw [← sum_product']
  apply sum_bij' (fun X _ => (X ∩ Cᶜ, X ∩ C)) (fun p _ => p.1 ∪ p.2)
  · intro X h
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_low.mpr ⟨inter_subset_right,mem_ball.mp h⟩⟩
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    have hy := mem_powerset.mp hy
    obtain ⟨hz,hc⟩ := mem_low.mp hz
    apply mem_ball.mpr
    change ((Y ∪ Z) ∩ C).card ≤ a
    exact (card_le_card (show (Y ∪ Z) ∩ C ⊆ Z from fun x hx => by
      obtain ⟨hu,hc⟩ := mem_inter.mp hx
      exact (mem_union.mp hu).resolve_left fun h => mem_compl.mp (hy h) hc)).trans hc
  · intro X _
    ext
    simp only [mem_union,mem_inter,mem_compl]
    tauto
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    have hy : Y ⊆ Cᶜ := mem_powerset.mp hy
    have hz : Z ⊆ C := (mem_low.mp hz).1
    apply Prod.ext <;> ext x <;> simp only [mem_union,mem_inter,mem_compl]
    all_goals
      have hm : x ∈ Y → x ∉ C := fun h => mem_compl.mp (hy h)
      have hn : x ∈ Z → x ∈ C := fun h => hz h
      tauto
  · intro X _
    change w^X.card = w^(X ∩ Cᶜ).card * w^(X ∩ C).card
    rw [← pow_add, ← sdiff_eq_inter_compl, add_comm, card_inter_add_card_sdiff]

theorem weight_product (w : R) (hr : 0 < r) (hl : l ≤ n)
    (hc : C.card = n-l) {a : Fin r → ℕ} (ha : Balanced (n-t-l) a) :
    (∏ i, weight w (ball C (a i))) = score w r n t l := by
  simp_rw [weight_ball, hc, Nat.sub_sub_self hl]
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin, ← pow_mul,
    Nat.mul_comm l r, ha.prod hr (S w (n-l)), ← mul_assoc]
  rfl

theorem Block.card {F : Fin r → Family n} (hb : Block t l F) (hr : 0 < r)
    (hl : l ≤ n) : (∏ i, (F i).card) = score (1 : ℕ) r n t l := by
  obtain ⟨C,hc,a,ha,hf⟩ := hb
  rw [← weight_product 1 hr hl hc ha]
  exact prod_congr rfl fun i _ => by rw [hf,weight_one,← dual_omissions,card_dual]

theorem block_exists (hr : 0 < r) (n t l : ℕ) :
    ∃ F : Fin r → Family n, Block t l F := by
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show n-l ≤ (univ : PointSet n).card by simp)
  obtain ⟨a,ha⟩ := balanced_exists hr (n-t-l)
  exact ⟨fun i => omissions C (a i), C,hc,a,ha,fun _ => rfl⟩

theorem attainment (hr : 0 < r) (ht : t ≤ n) :
    ∃ F : Fin r → Family n, Cross t F ∧ (∏ i, (F i).card) = M r n t := by
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup (range (n-t+1)) ⟨0,by simp⟩ (score (1 : ℕ) r n t)
  obtain ⟨F,hb⟩ := block_exists hr n t l
  rw [mem_range] at hl
  exact ⟨F,hb.cross ht (by omega),(hb.card hr (by omega)).trans he.symm⟩

theorem vc_attainment (hr : 0 < r) {u : ℕ} (hu : u ≤ n) :
    ∃ F : Fin r → Family n, VCLe u F ∧ (∏ i, (F i).card) = M r n (n-u) := by
  obtain ⟨F,hf,he⟩ := attainment hr (Nat.sub_le n u)
  have h := (cross_iff (Nat.sub_le n u) F).mp hf
  rw [Nat.sub_sub_self hu] at h
  exact ⟨_,h.vc,by simpa using he⟩
end EF
