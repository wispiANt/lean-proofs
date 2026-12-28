module

public import Joined.EntropySampling

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

/-- Finite distributions on the three row variables for the prescribed pool.
The final relative entropy is the cost of (Q,Y) against a uniform Q and a
conditionally uniform Y. Its Q marginal is uniform by the preceding equation. -/
def PrescribedPool (m n k l u v : ℕ) (R C : ℝ) (p : RowPair m n → ℝ) : Prop :=
  let S := productSlice m n k l
  let T := productSlice m n u v
  let Ω := (T ×ˢ S).filter fun QY => QY.2.1 ⊆ QY.1.1 ∧ QY.2.2 ⊆ QY.1.2
  ∃ w : RowPair m n × (RowPair m n × RowPair m n) → ℝ,
    IsFiniteLaw (S ×ˢ Ω) w ∧
    (∀ X ∈ S, ∑ QY ∈ Ω, w (X,QY) = p X) ∧
    (∀ Q ∈ T, ∑ X ∈ S, ∑ QY ∈ Ω.filter (fun QY => QY.1 = Q), w (X,QY) =
      (T.card : ℝ)⁻¹) ∧
    (∑ J ∈ S ×ˢ Ω, w J * (((J.1.1 \ J.2.2.1).card : ℝ) +
        ((J.1.2 \ J.2.2.2).card : ℝ))) ≤ C * (1 + cost S p / Real.log R) ∧
    cost Ω (fun QY => ∑ X ∈ S, w (X,QY)) ≤ 5 * cost S p

def Stmt_2_15 : Prop :=
  ∃ (R₀ : ℕ) (C : ℝ), 1 < R₀ ∧ 0 < C ∧
    (∀ M k R : ℕ, R₀ ≤ R → R*k ≤ M →
      ∀ p : RowPair M 0 → ℝ, IsFiniteLaw (productSlice M 0 k 0) p →
        PrescribedPool M 0 k 0 (R*k) 0 R C p) ∧
    (∀ m n k l u v R : ℕ, R₀ ≤ R → R*k ≤ u → R*l ≤ v → u ≤ m → v ≤ n →
      ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
        PrescribedPool m n k l u v R (2*C) p)

end Window

namespace WindowCompare

open Window

/-- The independent uniform-pool construction covers the regime where the
entropy budget already pays for every prescribed label. -/
theorem prescribed_pool_large_cost (m n k l u v : ℕ) (hku : k ≤ u) (hlv : l ≤ v)
    (hum : u ≤ m) (hvn : v ≤ n) {R : ℝ} (hR : 1 < R)
    (p : RowPair m n → ℝ) (hp : IsFiniteLaw (productSlice m n k l) p)
    (hbig : ((k : ℝ) + l) * Real.log R ≤ cost (productSlice m n k l) p) :
    PrescribedPool m n k l u v R 1 p := by
  classical
  let S := productSlice m n k l
  let T := productSlice m n u v
  let Ω := (T ×ˢ S).filter fun QY => QY.2.1 ⊆ QY.1.1 ∧ QY.2.2 ⊆ QY.1.2
  let N := u.choose k * v.choose l
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hku) (Nat.choose_pos hlv)
  have hT : T.Nonempty :=
    (powersetCard_nonempty.mpr (by simpa using hum)).product
      (powersetCard_nonempty.mpr (by simpa using hvn))
  have hTr : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hF (Q : RowPair m n) (hQ : Q ∈ T) :
      (Ω.filter (fun QY => QY.1 = Q)).card = N := by
    have hc₁ := (mem_powersetCard.mp (mem_product.mp hQ).1).2
    have hc₂ := (mem_powersetCard.mp (mem_product.mp hQ).2).2
    have hmap : Ω.filter (fun QY => QY.1 = Q) =
      (Q.1.powersetCard k ×ˢ Q.2.powersetCard l).map
        ⟨fun Y => (Q,Y), fun _ _ h => congrArg Prod.snd h⟩ := by
      ext Z
      rcases Z with ⟨P,Y⟩
      constructor
      · intro hz
        obtain ⟨hZ, hP⟩ := mem_filter.mp hz
        change P = Q at hP
        subst P
        obtain ⟨hZ, hsub⟩ := mem_filter.mp hZ
        obtain ⟨_, hY⟩ := mem_product.mp hZ
        obtain ⟨h₁,h₂⟩ := mem_product.mp hY
        exact mem_map.mpr ⟨Y, mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨hsub.1,(mem_powersetCard.mp h₁).2⟩,
           mem_powersetCard.mpr ⟨hsub.2,(mem_powersetCard.mp h₂).2⟩⟩, rfl⟩
      · intro hz
        obtain ⟨Z,hZ,hYZ⟩ := mem_map.mp hz
        change (Q,Z) = (P,Y) at hYZ
        have hP : P = Q := (congrArg Prod.fst hYZ).symm
        have hZY : Z = Y := congrArg Prod.snd hYZ
        subst P
        subst Z
        obtain ⟨h₁,h₂⟩ := mem_product.mp hZ
        obtain ⟨hsub₁,hc₁⟩ := mem_powersetCard.mp h₁
        obtain ⟨hsub₂,hc₂⟩ := mem_powersetCard.mp h₂
        have hS' : Y ∈ S := mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _,hc₁⟩, mem_powersetCard.mpr ⟨subset_univ _,hc₂⟩⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hQ,hS'⟩,hsub₁,hsub₂⟩,rfl⟩
    rw [hmap, card_map, card_product, card_powersetCard, card_powersetCard, hc₁, hc₂]
  have hΩ : Ω.card = T.card * N := by
    calc
      Ω.card = ∑ z ∈ Ω, (1 : ℕ) := by simp
      _ = ∑ Q ∈ T, ∑ z ∈ Ω.filter (fun z => z.1 = Q), (1 : ℕ) :=
        (sum_fiberwise_of_maps_to (g := Prod.fst) (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1) _).symm
      _ = ∑ Q ∈ T, N := sum_congr rfl fun Q hQ => by
        rw [sum_const]
        change (Ω.filter (fun z => z.1 = Q)).card * 1 = N
        rw [mul_one, hF Q hQ]
      _ = _ := by simp [nsmul_eq_mul]
  have hΩ₀ : 0 < (Ω.card : ℝ) := by rw [hΩ, Nat.cast_mul]; positivity
  let w (Z : RowPair m n × (RowPair m n × RowPair m n)) := p Z.1 / Ω.card
  have hw₀ (Z : RowPair m n × (RowPair m n × RowPair m n)) (hZ : Z ∈ S ×ˢ Ω) : 0 ≤ w Z :=
    div_nonneg (hp.1 _ (mem_product.mp hZ).1) hΩ₀.le
  have hrow (X : RowPair m n) : (∑ QY ∈ Ω, w (X,QY)) = p X := by
    simp only [w, sum_const, nsmul_eq_mul]
    field_simp
  have hw₁ : ∑ Z ∈ S ×ˢ Ω, w Z = 1 := by
    rw [sum_product, sum_congr rfl (fun X _ => hrow X)]
    exact hp.2
  have hQY (QY : RowPair m n × RowPair m n) : (∑ X ∈ S, w (X,QY)) = (Ω.card : ℝ)⁻¹ := by
    simp only [w, ← sum_div]
    change (∑ i ∈ productSlice m n k l, p i) / Ω.card = _
    rw [hp.2, one_div]
  have hQ (Q : RowPair m n) (hQ : Q ∈ T) :
      (∑ X ∈ S, ∑ QY ∈ Ω.filter (fun QY => QY.1 = Q), w (X,QY)) = (T.card : ℝ)⁻¹ := by
    rw [sum_comm, sum_congr rfl (fun QY _ => hQY QY), sum_const, nsmul_eq_mul, hF Q hQ,
      hΩ, Nat.cast_mul]
    field_simp
    simp [N, Nat.cast_mul, mul_comm]
  have hE : (∑ J ∈ S ×ˢ Ω, w J * (((J.1.1 \ J.2.2.1).card : ℝ) +
        ((J.1.2 \ J.2.2.2).card : ℝ))) ≤ (k : ℝ) + l := by
    calc
      _ ≤ ∑ J ∈ S ×ˢ Ω, w J * ((k : ℝ) + l) := by
        apply sum_le_sum
        intro J hJ
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hJ).1
        have h₁' := (mem_powersetCard.mp h₁).2
        have h₂' := (mem_powersetCard.mp h₂).2
        apply mul_le_mul_of_nonneg_left _ (hw₀ J hJ)
        have ha : (J.1.1 \ J.2.2.1).card ≤ k := h₁' ▸ card_le_card sdiff_subset
        have hb : (J.1.2 \ J.2.2.2).card ≤ l := h₂' ▸ card_le_card sdiff_subset
        exact_mod_cast add_le_add ha hb
      _ = _ := by rw [← sum_mul, hw₁, one_mul]
  have hcost : cost Ω (fun QY => ∑ X ∈ S, w (X,QY)) = 0 := by
    simp only [cost, hQY, inv_mul_cancel₀ hΩ₀.ne', Real.log_one, mul_zero, sum_const_zero]
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hc : (k : ℝ) + l ≤ cost S p / Real.log R := (le_div_iff₀ hlog).mpr hbig
  have hc₀ : 0 ≤ cost S p := (mul_nonneg (by positivity) hlog.le).trans hbig
  refine ⟨w, ⟨hw₀,hw₁⟩, fun X _ => hrow X, hQ, ?_, ?_⟩
  · exact hE.trans (by linarith)
  · rw [hcost]
    positivity

end WindowCompare
