module

public import Joined.PoolConditionalEntropy
public import Joined.PoolIndependent

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

/-- A target fits in the two prescribed pools. -/
def fitsPool {m n : ℕ} (Q Y : RowPair m n) : Prop := Y.1 ⊆ Q.1 ∧ Y.2 ⊆ Q.2
deriving Decidable

private theorem pool_target_slice {m n k l : ℕ} (Q : RowPair m n) :
    (productSlice m n k l).filter (fitsPool Q) = Q.1.powersetCard k ×ˢ Q.2.powersetCard l := by
  ext Y
  simp [productSlice, slice, fitsPool, mem_powersetCard]
  tauto

open Classical in
/-- A single prescribed-pool coupling expressed as a kernel conditional on
the pool. The reference target kernel is uniform on rows in that pool. -/
theorem prescribed_pool_conditional_kernel {m n k l u v : ℕ} {R C : ℝ}
    (p : RowPair m n → ℝ) (h : PrescribedPool m n k l u v R C p)
    (hku : k ≤ u) (hlv : l ≤ v) (hum : u ≤ m) (hvn : v ≤ n) :
    let S := productSlice m n k l
    let T := productSlice m n u v
    let ref (Q Y : RowPair m n) :=
      if fitsPool Q Y then (((u.choose k * v.choose l : ℕ) : ℝ))⁻¹ else 0
    ∃ H : RowPair m n → (RowPair m n × RowPair m n) → ℝ,
      (∀ Q ∈ T, IsFiniteLaw (S ×ˢ S) (H Q)) ∧
      (∀ Q ∈ T, ∀ X ∈ S, ∀ Y ∈ S, H Q (X,Y) ≠ 0 → fitsPool Q Y ∧ 0 < p X) ∧
      ((∑ Q ∈ T, ∑ z ∈ S ×ˢ S, H Q z *
        (((z.1.1 \ z.2.1).card : ℝ) + ((z.1.2 \ z.2.2).card : ℝ))) / T.card ≤
          C * (1 + cost S p / Real.log R)) ∧
      ((∑ Q ∈ T, relativeEntropy S (fun Y => ∑ X ∈ S, H Q (X,Y)) (ref Q)) / T.card ≤
          5 * cost S p) := by
  classical
  intro S T ref
  let F := (T ×ˢ S).filter fun Z => fitsPool Z.1 Z.2
  have hF (Q : RowPair m n) :
      F.filter (fun Z => Z.1 = Q) =
        if Q ∈ T then (S.filter (fitsPool Q)).map
          ⟨fun Y => (Q,Y), fun _ _ he => congrArg Prod.snd he⟩ else ∅ := by
    ext Z
    rcases Z with ⟨Q',Y⟩
    by_cases hQ : Q ∈ T
    · rw [if_pos hQ]
      constructor
      · intro h
        obtain ⟨hZ,he⟩ := mem_filter.mp h
        obtain ⟨hZY,hfit⟩ := mem_filter.mp hZ
        obtain ⟨_,hY⟩ := mem_product.mp hZY
        change Q' = Q at he
        subst Q'
        exact mem_map.mpr ⟨Y,mem_filter.mpr ⟨hY,hfit⟩,rfl⟩
      · intro h
        obtain ⟨Y',hY',he⟩ := mem_map.mp h
        change (Q,Y') = (Q',Y) at he
        cases he
        obtain ⟨hY,hfit⟩ := mem_filter.mp hY'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hQ,hY⟩,hfit⟩,rfl⟩
    · simp only [hQ, ite_false, notMem_empty, F, mem_filter, mem_product]
      exact iff_false_intro (by rintro ⟨⟨⟨hQ',_⟩,_⟩, rfl⟩; exact hQ hQ')
  have hFsum (Q : RowPair m n) (hQ : Q ∈ T) (G : RowPair m n × RowPair m n → ℝ) :
      (∑ Z ∈ F.filter (fun Z => Z.1 = Q), G Z) =
      ∑ Y ∈ S.filter (fitsPool Q), G (Q,Y) := by
    rw [hF, if_pos hQ, sum_map]
    rfl
  have hFcard (Q : RowPair m n) (hQ : Q ∈ T) :
      (F.filter (fun Z => Z.1 = Q)).card = u.choose k * v.choose l := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hQ
    rw [hF, if_pos hQ, card_map, pool_target_slice, card_product, card_powersetCard, card_powersetCard,
      (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2]
  have hsize : F.card = T.card * (u.choose k * v.choose l) := by
    calc
      _ = ∑ Z ∈ F, (1 : ℕ) := by simp
      _ = ∑ Q ∈ T, ∑ Z ∈ F.filter (fun Z => Z.1 = Q), (1 : ℕ) :=
        (sum_fiberwise_of_maps_to (g := Prod.fst) (fun z hz =>
          (mem_product.mp (mem_filter.mp hz).1).1) _).symm
      _ = ∑ Q ∈ T, (F.filter (fun Z => Z.1 = Q)).card := by simp
      _ = _ := by rw [sum_congr rfl hFcard, sum_const, nsmul_eq_mul]; rfl
  have hTne : T.Nonempty :=
    (powersetCard_nonempty.mpr (by simpa using hum)).product (powersetCard_nonempty.mpr (by simpa using hvn))
  have hT : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hN : (0 : ℝ) < (u.choose k * v.choose l : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hku) (Nat.choose_pos hlv)
  obtain ⟨w, hw, hrow, hpool, hmiss, hent⟩ := h
  change IsFiniteLaw (S ×ˢ F) w at hw
  change ∀ X ∈ S, ∑ Z ∈ F, w (X,Z) = p X at hrow
  change ∀ Q ∈ T, ∑ X ∈ S, ∑ Z ∈ F.filter (fun Z => Z.1 = Q), w (X,Z) = (T.card : ℝ)⁻¹ at hpool
  let H (Q : RowPair m n) (z : RowPair m n × RowPair m n) :=
    if fitsPool Q z.2 then (T.card : ℝ) * w (z.1,(Q,z.2)) else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hX,hY⟩ := mem_product.mp hz
      unfold H
      split_ifs with hy
      · exact mul_nonneg hT.le (hw.1 _ (mem_product.mpr ⟨hX,
          mem_filter.mpr ⟨mem_product.mpr ⟨hQ,hY⟩,hy⟩⟩))
      · exact le_rfl
    · have hp := hpool Q hQ
      simp_rw [hFsum Q hQ] at hp
      rw [sum_product]
      have he (X : RowPair m n) :
          (∑ Y ∈ S, H Q (X,Y)) = (T.card : ℝ) * ∑ Y ∈ S.filter (fitsPool Q), w (X,(Q,Y)) := by
        rw [mul_sum, sum_filter]
      simp_rw [he, ← mul_sum]
      rw [hp, mul_inv_cancel₀ hT.ne']
  · intro Q hQ X hX Y hY hnonzero
    have hf : fitsPool Q Y := by by_contra hf; simp [H,hf] at hnonzero
    have hw₀ : w (X,(Q,Y)) ≠ 0 := by
      intro hw₀
      exact hnonzero (by simp [H,hf,hw₀])
    have hYF : (Q,Y) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨hQ,hY⟩,hf⟩
    have hwpos := lt_of_le_of_ne (hw.1 _ (mem_product.mpr ⟨hX,hYF⟩)) (Ne.symm hw₀)
    refine ⟨hf,hwpos.trans_le ?_⟩
    rw [← hrow X hX]
    exact single_le_sum (fun z hz => hw.1 _ (mem_product.mpr ⟨hX,hz⟩)) hYF
  · let G (X Y : RowPair m n) := (((X.1 \ Y.1).card : ℝ) + ((X.2 \ Y.2).card : ℝ))
    have he (Q : RowPair m n) (hQ : Q ∈ T) :
        (∑ z ∈ S ×ˢ S, H Q z * G z.1 z.2) =
          (T.card : ℝ) * ∑ X ∈ S, ∑ Z ∈ F.filter (fun Z => Z.1 = Q), w (X,Z) * G X Z.2 := by
      rw [sum_product, mul_sum]
      apply sum_congr rfl
      intro X _
      rw [hFsum Q hQ, mul_sum, sum_filter]
      exact sum_congr rfl fun Y _ => by dsimp [H]; split_ifs <;> ring
    have hrew :
        (∑ Q ∈ T, ∑ X ∈ S, ∑ Z ∈ F.filter (fun Z => Z.1 = Q), w (X,Z) * G X Z.2) =
          ∑ J ∈ S ×ˢ F, w J * G J.1 J.2.2 := by
      rw [sum_comm, sum_product]
      exact sum_congr rfl fun X _ =>
        sum_fiberwise_of_maps_to (g := Prod.fst) (fun z hz =>
          (mem_product.mp (mem_filter.mp hz).1).1) _
    change (∑ Q ∈ T, ∑ z ∈ S ×ˢ S, H Q z * G z.1 z.2) / T.card ≤ _
    rw [sum_congr rfl he, ← mul_sum, hrew, mul_div_cancel_left₀ _ hT.ne']
    exact hmiss
  · let W (Z : RowPair m n × RowPair m n) := ∑ X ∈ S, w (X,Z)
    have he (Q : RowPair m n) (hQ : Q ∈ T) :
        relativeEntropy S (fun Y => ∑ X ∈ S, H Q (X,Y)) (ref Q) =
          (T.card : ℝ) * ∑ Z ∈ F.filter (fun Z => Z.1 = Q),
            W Z * Real.log (W Z * F.card) := by
      rw [relativeEntropy, hFsum Q hQ, mul_sum, sum_filter]
      apply sum_congr rfl
      intro Y hY
      by_cases hy : fitsPool Q Y
      · simp only [H, hy, if_true, ref, ← mul_sum, W, div_inv_eq_mul, ← mul_assoc]
        rw [hsize]
        push_cast
        ring_nf
      · simp [H,ref,hy]
    rw [sum_congr rfl he, ← mul_sum, mul_div_cancel_left₀ _ hT.ne',
      sum_fiberwise_of_maps_to (g := Prod.fst) (fun z hz =>
        (mem_product.mp (mem_filter.mp hz).1).1)]
    exact hent

end WindowRanks
