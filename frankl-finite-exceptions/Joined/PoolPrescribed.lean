module

public import Joined.PoolProductLaw
public import Joined.PoolRowLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

def poolPairReorder (m n : ℕ) :
    ((Row m × Row m) × (Row n × Row n)) ≃ (RowPair m n × RowPair m n) where
  toFun b := ((b.1.1,b.2.1),(b.1.2,b.2.2))
  invFun b := ((b.1.1,b.2.1),(b.1.2,b.2.2))
  left_inv b := by cases b; rfl
  right_inv b := by cases b; rfl

theorem pool_pair_reorder {m n k l u v : ℕ} :
    (poolRowPair m k u ×ˢ poolRowPair n l v).map (poolPairReorder m n).toEmbedding =
      ((productSlice m n u v) ×ˢ (productSlice m n k l)).filter
        (fun QY => QY.2.1 ⊆ QY.1.1 ∧ QY.2.2 ⊆ QY.1.2) := by
  ext b
  rw [mem_map_equiv]
  simp only [poolPairReorder, Equiv.coe_fn_symm_mk, poolRowPair, productSlice, mem_product, mem_filter]
  tauto

theorem pool_law_prescribed {m n k l u v : ℕ} {p : RowPair m n → ℝ} {R C : ℝ}
    (W : FinitePoolLaw (productSlice m n k l) (poolRowPair m k u ×ˢ poolRowPair n l v)
      (productSlice m n u v) (fun b => (b.1.1,b.2.1))
      (fun a b => ((sdiff a.1 b.1.2).card : ℝ) + (sdiff a.2 b.2.2).card) p R C) :
    PrescribedPool m n k l u v R C p := by
  classical
  let S := productSlice m n k l
  let T := productSlice m n u v
  let B := poolRowPair m k u ×ˢ poolRowPair n l v
  let e := poolPairReorder m n
  have hMap : B.map e.toEmbedding =
      (T ×ˢ S).filter (fun QY => QY.2.1 ⊆ QY.1.1 ∧ QY.2.2 ⊆ QY.1.2) := pool_pair_reorder
  dsimp only [PrescribedPool]
  rw [← hMap]
  refine ⟨fun z => W.joint (z.1,e.symm z.2), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact W.law.1 _ (mem_product.mpr ⟨(mem_product.mp hz).1, by
      simpa only [mem_map_equiv] using (mem_product.mp hz).2⟩)
  · rw [sum_product]
    simp only [sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact (sum_product S B W.joint).symm.trans W.law.2
  · intro a ha
    simpa only [sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using W.input a ha
  · intro Q hQ
    simp only [sum_filter, sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    change (∑ a ∈ S, ∑ b ∈ B, if (b.1.1,b.2.1) = Q then W.joint (a,b) else 0) = _
    simpa only [sum_filter] using W.pool Q hQ
  · rw [sum_product]
    simp only [sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    change (∑ a ∈ S, ∑ b ∈ B, W.joint (a,b) * (((sdiff a.1 b.1.2).card : ℝ) + (sdiff a.2 b.2.2).card)) ≤ _
    rw [← sum_product S B (fun z => W.joint z *
      (((sdiff z.1.1 z.2.1.2).card : ℝ) + (sdiff z.1.2 z.2.2.2).card))]
    exact W.misses
  · simpa only [cost, sum_map, card_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using W.output

theorem prescribe_pool : Stmt_2_15 := by
  let C₁ := 8 + max 0 poolTailConstant
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hmain (m n k l u v R : ℕ) (hR : 256 ≤ R) (hu : R*k ≤ u) (hv : R*l ≤ v)
      (hum : u ≤ m) (hvn : v ≤ n) (p : RowPair m n → ℝ)
      (hp : IsFiniteLaw (productSlice m n k l) p) :
      PrescribedPool m n k l u v R (2*C₁) p := by
    have hR' : (256 : ℝ) ≤ R := by exact_mod_cast hR
    have hR₁ : (1 : ℝ) < R := by linarith
    have hRₙ : 1 ≤ R := by omega
    have hku : k ≤ u := (Nat.le_mul_of_pos_left _ (by omega)).trans hu
    have hlv : l ≤ v := (Nat.le_mul_of_pos_left _ (by omega)).trans hv
    have hroot : (4 : ℝ) ≤ Real.sqrt (Real.sqrt R) := by
      have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hR')
      have h₁ : Real.sqrt (Real.sqrt 256) = 4 := by norm_num
      rwa [h₁] at h
    have hpow : (R : ℝ) = (Real.sqrt (Real.sqrt R))^4 := by
      rw [show (Real.sqrt (Real.sqrt R))^4 = ((Real.sqrt (Real.sqrt R))^2)^2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlog : 4 ≤ Real.log (R : ℝ) := by
      have hex : Real.exp 4 < 256 := by
        calc
          Real.exp 4 = Real.exp 1 ^ 4 := by
            rw [← Real.exp_nat_mul]
            norm_num
          _ < (3 : ℝ)^4 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
          _ < _ := by norm_num
      exact (Real.le_log_iff_exp_le (by positivity : 0 < (R : ℝ))).mpr (hex.le.trans hR')
    have hs : (slice m k).Nonempty := powersetCard_nonempty.mpr (by simpa using hku.trans hum)
    have hs' : (slice n l).Nonempty := powersetCard_nonempty.mpr (by simpa using hlv.trans hvn)
    have ht : (poolRowPair m k u).Nonempty := by
      rw [← card_pos, pool_row_pair_card]
      exact Nat.mul_pos (Nat.choose_pos hum) (Nat.choose_pos hku)
    have ht' : (poolRowPair n l v).Nonempty := by
      rw [← card_pos, pool_row_pair_card]
      exact Nat.mul_pos (Nat.choose_pos hvn) (Nat.choose_pos hlv)
    obtain ⟨W⟩ := pool_product_law hR₁ hC₁ hs hs' ht ht' hp
      (fun q hq => pool_row_law q hq hku hum hroot hpow (by exact_mod_cast hu) hlog)
      (fun q hq => pool_row_law q hq hlv hvn hroot hpow (by exact_mod_cast hv) hlog)
    exact pool_law_prescribed W
  refine ⟨256,2*C₁,by decide,by dsimp [C₁]; positivity, ?_, ?_⟩
  · intro M k R hR hM p hp
    exact hmain M 0 k 0 (R*k) 0 R hR le_rfl (by simp) hM le_rfl p hp
  · intro m n k l u v R hR hu hv hum hvn p hp
    have h := hmain m n k l u v R hR hu hv hum hvn p hp
    obtain ⟨w,hw,hx,hq,hm,he⟩ := h
    have hD : 0 ≤ cost (productSlice m n k l) p := by
      have hnonempty : (productSlice m n k l).Nonempty :=
        (card_pos.mp (by
          have h := hp.2
          by_contra! hz
          have he : productSlice m n k l = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
          simp [he] at h))
      exact cost_nonnegative hnonempty hp
    have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    refine ⟨w,hw,hx,hq,hm.trans ?_,he⟩
    have hh : 0 ≤ 1 + cost (productSlice m n k l) p / Real.log R := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hh

def PrescribedPoolComparison (m n k l u v : ℕ) (R C : ℝ) (p : RowPair m n → ℝ) : Prop :=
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
    cost Ω (fun QY => ∑ X ∈ S, w (X,QY)) ≤ ((1 : ℝ) + 1 + 1 + 1 + 1) * cost S p

def poolDouble (C : ℝ) : ℝ := C+C

def PoolStatement : Prop :=
  ∃ (R₀ : ℕ) (C : ℝ), 1 < R₀ ∧ 0 < C ∧
    (∀ M k R : ℕ, R₀ ≤ R → R*k ≤ M →
      ∀ p : RowPair M 0 → ℝ, IsFiniteLaw (productSlice M 0 k 0) p →
        PrescribedPoolComparison M 0 k 0 (R*k) 0 R C p) ∧
    (∀ m n k l u v R : ℕ, R₀ ≤ R → R*k ≤ u → R*l ≤ v → u ≤ m → v ≤ n →
      ∀ p : RowPair m n → ℝ, IsFiniteLaw (productSlice m n k l) p →
        PrescribedPoolComparison m n k l u v R (poolDouble C) p)

theorem prescribe_pool_comparison : PoolStatement := by
  have he : (1 : ℝ) + 1 + 1 + 1 + 1 = 5 := by norm_num
  have hd (C : ℝ) : poolDouble C = 2*C := by simp only [poolDouble, two_mul]
  simpa only [PoolStatement, PrescribedPoolComparison, Stmt_2_15, PrescribedPool, hd, he]
    using prescribe_pool

end WindowCompare
