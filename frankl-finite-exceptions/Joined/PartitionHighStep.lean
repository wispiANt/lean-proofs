module

public import Joined.PartitionHighBounds

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

theorem partition_high_step_left {V W : Finset ℕ} {h k l x : ℕ} {a η Δ : ℝ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (ha : 0 < a) (ha' : a < 1) (hη : 0 < η) (hΔ : η ≤ Δ) (hΔ' : Δ ≤ 1-a/2)
    (hbig : 100/a ≤ (h : ℝ))
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hinc : PartitionIncreasing V W (fun A B => -F A B))
    (cap : partitionLinkCap V W k l F Δ)
    (hx : x ∈ V)
    (hmax : deg V k (partitionFirstMarginal W l F) x = Δ)
    (hsmall : partitionMean V W k l F ≤ a*η^2/16384)
    (hsm' : partitionMean V W k l F ≤ η/4) :
    let b := partitionMean V W k l F
    ∃ P ⊆ V, P.card = k ∧ ∃ Q ⊆ W, Q.card = l ∧ F P Q = 0 ∧
      partitionMean (sdiff V P) (sdiff W Q) k l F ≤ b - η/(2*h) ∧
      partitionLinkCap (sdiff V P) (sdiff W Q) k l F (Δ+(2+1000/a)/h) := by
  classical
  let U := V.erase x
  let b := partitionMean V W k l F
  let m := b - (Δ-b)/((h : ℝ)-1)
  have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hph : (0 : ℝ) < h := by linarith
  have hph₁ : (0 : ℝ) < (h : ℝ)-1 := by linarith
  have hv : 2*k ≤ V.card := by rw [hV]; nlinarith
  have hw : 2*l ≤ W.card := by rw [hW]; nlinarith
  have hU : U.card = h*k-1 := by rw [card_erase_of_mem hx,hV]
  have hUne : U.Nonempty := card_pos.mp (by omega)
  have hWne : W.Nonempty := card_pos.mp (by omega)
  let y := U.min' hUne
  let z := W.min' hWne
  have hy : y ∈ U := min'_mem U hUne
  have hz : z ∈ W := min'_mem W hWne
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyV : y ∈ V := mem_of_mem_erase hy
  let Y := U.erase y
  let Z := W.erase z
  let d (A B : Finset ℕ) := partitionMean (sdiff U A) (sdiff W B) k l F
  let e (A B : Finset ℕ) := partitionMean (sdiff Y A) (sdiff W B) (k-1) l (fun C D => F (insert y C) D)
  let f (A B : Finset ℕ) := partitionMean (sdiff U A) (sdiff Z B) k (l-1) (fun C D => F C (insert z D))
  let μ := partitionMean Y W (k-1) l (fun C D => F (insert y C) D)
  let ν := partitionMean U Z k (l-1) (fun C D => F C (insert z D))
  let u := η/(4*(h : ℝ))
  let v := (1000/a)/(h : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv₀ : 0 < v := by dsimp [v]; positivity
  have hF₀ (A B : Finset ℕ) : 0 ≤ F A B := (hF A B).elim (fun h => h.symm ▸ le_rfl) (fun h => h.symm ▸ zero_le_one)
  have hF₁ (A B : Finset ℕ) : F A B ≤ 1 := (hF A B).elim (fun h => h.symm ▸ zero_le_one) (fun h => h.symm ▸ le_rfl)
  have hY : Y.card = h*k-2 := by rw [card_erase_of_mem hy,hU]; omega
  have hZ : Z.card = h*l-1 := by rw [card_erase_of_mem hz,hW]
  have hyv : k-1 ≤ Y.card := by omega
  have hzv : l ≤ Z.card := by omega
  have hvd : k+(k-1) ≤ U.card := by omega
  have heq : partitionMean U W k l F = m := by
    have hmean := partition_product_mean_through hV hW (by omega) hk hx F
    have hs (P : Finset ℕ) : sdiff V (insert x P) = sdiff U P := by
      ext t
      simp [U, and_assoc, and_left_comm, not_or]
    simp only [hs] at hmean
    change partitionMean U W (k-1) l d = b - (deg V k (partitionFirstMarginal W l F) x-b)/((h : ℝ)-1) at hmean
    rw [hmax] at hmean
    exact (partition_product_deletion_mean hvd (show l+l ≤ W.card by omega) F).symm.trans hmean
  have hμle : ((h : ℝ)-1)*μ ≤ h*Δ := by
    have hs := partition_same_link_survival_mean hV hW (by omega) hk hx hyV hyx.symm F hF₀
    have he : Y = (V.erase y).erase x := erase_right_comm
    have hmean := partition_product_deletion_mean
      (by rw [hY]; omega : (k-1)+(k-1) ≤ Y.card) (show l+l ≤ W.card by omega) (fun C D => F (insert y C) D)
    dsimp only at hs
    rw [← he, hmean] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (cap.1 y hyV) hph.le)
  have hνle : ((h : ℝ)-1)*ν ≤ h*Δ := by
    have hs := partition_other_link_survival_mean hV hW (by omega) hk hl hx hz F hF₀
    have hmean := partition_product_deletion_mean hvd (by rw [hZ]; omega : (l-1)+l ≤ Z.card)
      (fun C D => F C (insert z D))
    dsimp only at hs
    change ((h : ℝ)-1)*avg U (k-1) (fun A => avg Z l (fun B =>
      avg (sdiff U A) k (fun C => avg (sdiff Z B) (l-1) (fun D => F C (insert z D))))) ≤ _ at hs
    rw [hmean, partition_average_commute V Z k (l-1) (fun C D => F C (insert z D))] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (cap.2 z hz) hph.le)
  have hmean_bound (s : ℝ) (hs : ((h : ℝ)-1)*s ≤ h*Δ) : s ≤ Δ+2/(h : ℝ) := by
    have hΔ₁ : 0 ≤ Δ ∧ Δ ≤ 1 := ⟨le_trans hη.le hΔ, by linarith⟩
    have h₁ : s ≤ Δ + 1/((h : ℝ)-1) := by
      rw [show Δ + 1/((h : ℝ)-1) = (Δ*((h : ℝ)-1)+1)/((h : ℝ)-1) by field_simp]
      apply (le_div_iff₀ hph₁).mpr
      nlinarith only [hs,hΔ₁.2]
    have h₂ : (1 : ℝ)/((h : ℝ)-1) ≤ 2/h := by rw [div_le_div_iff₀ hph₁ hph]; linarith
    exact h₁.trans (add_le_add le_rfl h₂)
  have hb₀ : 0 ≤ b := partitionMean_nonneg hF₀
  have hmb : m ≤ b := sub_le_self _ (div_nonneg (by linarith : 0 ≤ Δ-b) hph₁.le)
  have hvarD := partition_high_variance_capped hh hk hl le_rfl (Nat.sub_le k 1) le_rfl le_rfl
    (by rw [hU]; omega : h*k-2 ≤ U.card) (by omega : h*l-2 ≤ W.card) F hF₀ hF₁
  have hvarE := partition_high_variance_capped hh hk hl (Nat.sub_le k 1) (Nat.sub_le k 1)
    le_rfl le_rfl (by omega : h*k-2 ≤ Y.card) (by omega : h*l-2 ≤ W.card)
    (fun A B => F (insert y A) B) (fun A B => hF₀ _ _) (fun A B => hF₁ _ _)
  have hvarF := partition_high_variance_capped hh hk hl le_rfl (Nat.sub_le k 1) (Nat.sub_le l 1)
    le_rfl (by omega : h*k-2 ≤ U.card) (by omega : h*l-2 ≤ Z.card)
    (fun A B => F A (insert z B)) (fun A B => hF₀ _ _) (fun A B => hF₁ _ _)
  rw [heq] at hvarD
  have hdErr : partitionMean U W (k-1) l (fun A B => (d A B-m)^2/u^2) ≤ a/16 := by
    rw [partitionMean_div, div_le_iff₀ (sq_pos_of_pos hu)]
    change (h : ℝ)^2 * partitionMean U W (k-1) l (fun A B => (d A B-m)^2) ≤ 64*m at hvarD
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hph)
    calc
      _ ≤ 64*m := hvarD
      _ ≤ 64*(a*η^2/16384) := by linarith
      _ = _ := by dsimp [u]; field_simp; ring
  have hcapE : μ ≤ 1 := avg_le (by omega) fun A _ _ => avg_le (by omega) fun B _ _ => hF₁ _ _
  have hcapF : ν ≤ 1 := avg_le (by omega) fun A _ _ => avg_le (by omega) fun B _ _ => hF₁ _ _
  have hvar {S T : Finset ℕ} {r s : ℕ} (G : Finset ℕ → Finset ℕ → ℝ)
      (hG : (h : ℝ)^2 * partitionMean S T r s (fun A B => G A B ^ 2) ≤ 64) :
      partitionMean S T r s (fun A B => G A B ^ 2) / v^2 ≤ a/16 := by
    apply (div_le_iff₀ (sq_pos_of_pos hv₀)).mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hph)
    refine hG.trans ?_
    have he : (h : ℝ)^2 * (a/16 * v^2) = (62500 : ℝ)/a := by dsimp [v]; field_simp; ring
    rw [he, le_div_iff₀ ha]
    linarith
  have hmaskE := hvar (fun A B => e A B-μ) (hvarE.trans (by linarith))
  have hmaskF := hvar (fun A B => f A B-ν) (hvarF.trans (by linarith))
  have hhit (r s : ℕ) (hr : (r : ℝ)/s ≤ 2/(h : ℝ)) :
      (r : ℝ)/s ≤ a/50 := by
    have h := (div_le_iff₀ ha).mp hbig
    exact hr.trans ((div_le_iff₀ hph).mpr (by linarith))
  have hitE : ((k-1 : ℕ) : ℝ)/U.card ≤ a/50 := by
    apply hhit
    have huR : (0 : ℝ) < U.card := by exact_mod_cast hUne.card_pos
    have he : (U.card : ℝ) = (h : ℝ)*k-1 := by rw [hU, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
    rw [div_le_div_iff₀ huR hph, he, Nat.cast_sub hk, Nat.cast_one]
    nlinarith [mul_pos hph (show (0 : ℝ) < k by exact_mod_cast hk)]
  have hitF : (l : ℝ)/W.card ≤ a/50 := by
    apply hhit
    have hW' : (W.card : ℝ) = (h : ℝ)*l := by exact_mod_cast hW
    rw [hW', show (l : ℝ)/(h*l) = 1/h by field_simp]
    exact div_le_div_of_nonneg_right (by norm_num) hph.le
  have hmask {S T : Finset ℕ} {r s t : ℕ} (ht : t ∈ S) (hr : r ≤ (S.erase t).card)
      (hs : s ≤ T.card) (E : Finset ℕ → Finset ℕ → ℝ)
      (h₁ : (r : ℝ)/S.card ≤ a/50)
      (h₂ : partitionMean (S.erase t) T r s (fun A B => (E A B)^2)/v^2 ≤ a/16) :
      partitionMean S T r s (fun A B => if t ∈ A then 1 else (E A B)^2/v^2) ≤ a/50+a/16 := by
    rw [partition_masked_error ht hr hs E]
    refine add_le_add h₁ (le_trans (mul_le_of_le_one_left ?_ ?_) h₂)
    · exact div_nonneg (partitionMean_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
    · exact sub_le_self _ (by positivity)
  have hE := hmask hy hyv (show l ≤ W.card by omega) (fun A B => e A B-μ) hitE hmaskE
  have hFmask : partitionMean U W (k-1) l (fun A B => if z ∈ B then 1 else (f A B-ν)^2/v^2) ≤ a/50+a/16 := by
    unfold partitionMean
    rw [partition_average_commute U W (k-1) l]
    exact hmask hz hzv (show k-1 ≤ U.card by omega) (fun B A => f A B-ν) hitF
      (by simpa only [partitionMean, partition_average_commute U Z (k-1) l] using hmaskF)
  have hAccept : partitionMean U W (k-1) l (fun A B => if F (insert x A) B = 0 then 1 else 0) = 1-Δ := by
    have he : (fun A B => if F (insert x A) B = 0 then (1 : ℝ) else 0) =
        fun A B => 1 - F (insert x A) B := by
      funext A B
      rcases hF (insert x A) B with h | h <;> norm_num [h]
    rw [he,partitionMean_sub,partitionMean_const (by omega) (by omega)]
    change 1-deg V k (partitionFirstMarginal W l F) x = _
    rw [hmax]
  have hpenalty : partitionMean U W (k-1) l (partitionHighPenalty y z m μ ν u v d e f) <
      partitionMean U W (k-1) l (fun A B => if F (insert x A) B = 0 then 1 else 0) := by
    rw [hAccept]
    unfold partitionHighPenalty
    simp only [partitionMean_add]
    linarith
  obtain ⟨A,hA,hAc,B,hB,hBc,hacc,hyA,hzB,hd',he',hf'⟩ := partition_high_candidate hu hv₀
    (fun A B => F (insert x A) B = 0) d e f hpenalty
  have hxA : x ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
  have hP : insert x A ⊆ V := insert_subset hx (hA.trans (erase_subset _ _))
  have hPc : (insert x A).card = k := by rw [card_insert_of_notMem hxA,hAc,Nat.sub_add_cancel hk]
  have hvRem : k ≤ (sdiff V (insert x A)).card := by rw [card_sdiff_of_subset hP,hPc]; omega
  have hwRem : l ≤ (sdiff W B).card := by rw [card_sdiff_of_subset hB,hBc]; omega
  have hVeq : sdiff V (insert x A) = sdiff U A := by ext t; simp [U,and_assoc,and_left_comm,not_or]
  have hyRem : y ∈ sdiff V (insert x A) := mem_sdiff.mpr ⟨hyV,by simp [hyx,hyA]⟩
  have hzRem : z ∈ sdiff W B := mem_sdiff.mpr ⟨hz,hzB⟩
  refine ⟨insert x A,hP,hPc,B,hB,hBc,hacc,?_,?_⟩
  · have hdd : d A B ≤ b-(Δ-b)/((h : ℝ)-1)+(η/4)/(h : ℝ) := by
      simpa only [u,m,div_div, mul_comm (h : ℝ) 4] using hd'
    rw [hVeq]
    exact high_link_density_drop (by linarith) hΔ (by linarith) hη.le (by positivity) hdd
  · have heq' : partitionLeftAfter V W k l F (insert x A) B y = e A B := by
      rw [partition_left_after_eq]
      have heq : sdiff (V.erase y) (insert x A) = sdiff Y A := by
        ext t
        simp [Y,U,and_assoc,and_left_comm,not_or]
      rw [heq]
      rfl
    have hflip : partitionLeftAfter W V l k (fun B A => F A B) B (insert x A) z = f A B := by
      rw [partition_left_after_eq, hVeq, partition_average_commute]
      rfl
    have hbnd₁ : e A B ≤ Δ+(2+1000/a)/h := by
      refine he'.trans ?_
      rw [add_div]
      dsimp only [v]
      exact (add_le_add (hmean_bound μ hμle) (le_rfl : (1000/a)/(h : ℝ) ≤ (1000/a)/h)).trans_eq (by ring)
    have hbnd₂ : f A B ≤ Δ+(2+1000/a)/h := by
      refine hf'.trans ?_
      rw [add_div]
      dsimp only [v]
      exact (add_le_add (hmean_bound ν hνle) (le_rfl : (1000/a)/(h : ℝ) ≤ (1000/a)/h)).trans_eq (by ring)
    refine ⟨?_,?_⟩
    · intro t ht
      have hm : y ≤ t := min'_le U t (mem_sdiff.mp (hVeq ▸ ht)).1
      have hinc' : Inc (sdiff V (insert x A))
          (fun C => -partitionFirstMarginal (sdiff W B) l F C) :=
        (partition_marginal_decreasing (W := sdiff W B) (l := l) F
          ⟨hinc.1,fun A => (hinc.2 A).mono sdiff_subset⟩).mono sdiff_subset
      have hz : partitionLeftAfter V W k l F (insert x A) B t ≤
          partitionLeftAfter V W k l F (insert x A) B y :=
        partition_link_decreasing hvRem _ hinc' hyRem ht hm
      exact hz.trans (heq'.trans_le hbnd₁)
    · intro t ht
      have hm : z ≤ t := min'_le W t (mem_sdiff.mp ht).1
      have hinc' : Inc (sdiff W B)
          (fun D => -partitionFirstMarginal (sdiff V (insert x A)) k (fun D C => F C D) D) :=
        (partition_marginal_decreasing (W := sdiff V (insert x A)) (l := k) (fun D C => F C D)
          ⟨hinc.2,fun B => (hinc.1 B).mono sdiff_subset⟩).mono sdiff_subset
      have hz : partitionLeftAfter W V l k (fun B A => F A B) B (insert x A) t ≤
          partitionLeftAfter W V l k (fun B A => F A B) B (insert x A) z :=
        partition_link_decreasing hwRem _ hinc' hzRem ht hm
      exact hz.trans (hflip.trans_le hbnd₂)

end WindowCompare
