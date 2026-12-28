module

public import Joined.Tree.GreedyRankMean
public import Joined.Tree.MergerRankSizes
public import Joined.Tree.TreeOrderRoom

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

private theorem cutoff_index_cast {lo hi : ℤ} (P : ℤ → Prop) (h : lo ≤ hi) :
    ((lastPassing lo hi P-lo).toNat : ℤ) = lastPassing lo hi P-lo :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (lastPassing_bounds h P).1)

theorem ordered_interval_marginal {m : ℕ} {s k : ℕ} (h : s+k ≤ m)
    (f : Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), f (orderInterval π.toEmbedding s k)) =
      𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding k) := by
  let id := Function.Embedding.refl (Fin m)
  have hS : orderInterval id s k ∈ slice m k :=
    mem_powersetCard.mpr ⟨subset_univ _, orderInterval_card id h⟩
  have hP : orderPrefix id k ∈ slice m k :=
    mem_powersetCard.mpr ⟨subset_univ _, orderPrefix_card id (by omega)⟩
  calc
    _ = 𝔼 X ∈ slice m k, f X := by
      simp_rw [interval_using_permutation]
      exact uniform_permuted_row hS f
    _ = _ := by
      have he (π : Equiv.Perm (Fin m)) : orderPrefix π.toEmbedding k = π • orderPrefix id k := by
        change orderPrefix (π.toEmbedding.trans id) k = _
        rw [orderPrefix,orderPrefix,map_refl,← image_smul,map_eq_image]
        rfl
      simp_rw [he]
      exact (uniform_permuted_row hP f).symm

set_option maxHeartbeats 900000 in
/-- Below the first completed group the actual ordered merger pays
a uniform per-row error on the broader mean window. -/
theorem ordered_clipped_merger_mean {m N n r a b K g L M : ℕ}
    (inside : Fin m ↪ Fin n) (outside : Fin N ↪ Fin n) (test : ℕ → Row n → Prop)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) :
    let Orders := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let lo (k : ℕ) := -(k : ℤ)*M
    let hi (k : ℕ) := (k : ℤ)*L
    let σ (π : Orders) := π.1.toEmbedding.trans inside
    let τ (π : Orders) := π.2.toEmbedding.trans outside
    let T (π : Orders) k s₀ u₀ (z : ℤ) :=
      test k (chainBlock (σ π) (τ π) s₀ u₀ (k*K) (k*g) z)
    let stop (π : Orders) k s₀ u₀ := lastPassing (lo k) (hi k) (T π k s₀ u₀)
    let greedy (π : Orders) := greedyRankCutoffs (σ π) (τ π) (a*K) (a*g) (b*K) (b*g)
      (lo a) (hi a) (hi a) (lo b) (hi b) (hi b) (test a) (test b)
    (∀ (π : Orders) (k s₀ u₀ : ℕ),
      (∀ z ∈ Icc (lo k) (hi k), 0 ≤ ((k*K : ℕ) : ℤ)+z ∧ (s₀ : ℤ)+((k*K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ ((k*g : ℕ) : ℤ)-z ∧ (u₀ : ℤ)+((k*g : ℕ) : ℤ)-z ≤ N) →
      ∀ z t, lo k < z → z ≤ t → t ≤ hi k → T π k s₀ u₀ t → T π k s₀ u₀ z) →
    (𝔼 π, (stop π a 0 0 : ℝ))+(𝔼 π, (stop π b 0 0 : ℝ)) ≤
      (𝔼 π, (((greedy π).1+(greedy π).2 : ℤ) : ℝ))+
        ((a+b : ℕ) : ℝ)*(230*(M : ℝ)^2/K) := by
  intro Orders lo hi σ τ T stop greedy hn
  let len (k : ℕ) := k*(M+L)
  have hlen (k : ℕ) : lo k+(len k : ℤ) = hi k := by
    dsimp only [len,lo,hi]
    push_cast
    ring
  have hclip (k : ℕ) : lo k ≤ hi k := by
    rw [← hlen]
    omega
  let s (z : ℤ) := (((a*K : ℕ) : ℤ)+z).toNat
  let u (z : ℤ) := (((a*g : ℕ) : ℤ)-z).toNat
  let X (π : Orders) := (stop π a 0 0-lo a).toNat
  let Y (π : Orders) (i : ℕ) :=
    (stop π b (s (lo a+i)) (u (lo a+i))-lo b).toNat
  let R (π : Orders) := (stop π b 0 0-lo b).toNat
  have hcast (π k s₀ u₀) : ((stop π k s₀ u₀-lo k).toNat : ℤ) =
      stop π k s₀ u₀-lo k := cutoff_index_cast _ (hclip k)
  have hbound (π k s₀ u₀) : (stop π k s₀ u₀-lo k).toNat ≤ len k := by
    apply Int.ofNat_le.mp
    rw [hcast]
    have h := (lastPassing_bounds (hclip k) (T π k s₀ u₀)).2
    change stop π k s₀ u₀ ≤ hi k at h
    rw [← hlen k] at h
    omega
  have hroom := greedy_room_of_group_size r a b K g L M m N hrows hLM hMK hMg hI hO
  have hbot (k : ℕ) : lo k ∈ Icc (lo k) (hi k) := mem_Icc.mpr ⟨le_rfl,hclip k⟩
  have fit₁ (z : ℤ) (hz : z ∈ Icc (lo a) (hi a)) :
      0 ≤ ((a*K : ℕ) : ℤ)+z ∧ (0 : ℤ)+((a*K : ℕ) : ℤ)+z ≤ m ∧
      0 ≤ ((a*g : ℕ) : ℤ)-z ∧ (0 : ℤ)+((a*g : ℕ) : ℤ)-z ≤ N := by
    obtain ⟨hi,ho,hi',ho',hI',hO'⟩ := hroom z (lo b) hz (hbot b)
    rw [Int.toNat_of_nonneg hi] at hI'
    rw [Int.toNat_of_nonneg ho] at hO'
    exact ⟨hi,by linarith only [hi',hI'],ho,by linarith only [ho',hO']⟩
  have fit₂ (z : ℤ) (hz : z ∈ Icc (lo a) (hi a))
      (w : ℤ) (hw : w ∈ Icc (lo b) (hi b)) :
      0 ≤ ((b*K : ℕ) : ℤ)+w ∧ (s z : ℤ)+((b*K : ℕ) : ℤ)+w ≤ m ∧
      0 ≤ ((b*g : ℕ) : ℤ)-w ∧ (u z : ℤ)+((b*g : ℕ) : ℤ)-w ≤ N := by
    obtain ⟨_,_,hi,ho,hI',hO'⟩ := hroom z w hz hw
    exact ⟨hi,hI',ho,hO'⟩
  have fit₀ (w : ℤ) (hw : w ∈ Icc (lo b) (hi b)) :
      0 ≤ ((b*K : ℕ) : ℤ)+w ∧ (0 : ℤ)+((b*K : ℕ) : ℤ)+w ≤ m ∧
      0 ≤ ((b*g : ℕ) : ℤ)-w ∧ (0 : ℤ)+((b*g : ℕ) : ℤ)-w ≤ N := by
    obtain ⟨hi,hI',ho,hO'⟩ := fit₂ (lo a) (hbot a) w hw
    exact ⟨hi,by linarith only [Int.natCast_nonneg (s (lo a)),hI'],
      ho,by linarith only [Int.natCast_nonneg (u (lo a)),hO']⟩
  have hmem (k i : ℕ) (hidx : i ≤ len k) : lo k+(i : ℤ) ∈ Icc (lo k) (hi k) := by
    rw [mem_Icc,← hlen]
    exact ⟨by omega,by omega⟩
  have hsurvive (π k s₀ u₀ i) (hidx : 0 < i) (hilen : i ≤ len k)
      (hnest : ∀ z t, lo k < z → z ≤ t → t ≤ hi k → T π k s₀ u₀ t → T π k s₀ u₀ z) :
      i ≤ (stop π k s₀ u₀-lo k).toNat ↔ T π k s₀ u₀ (lo k+i) := by
    rw [← Int.ofNat_le,hcast]
    have hz : lo k+(i : ℤ) ∈ Ioc (lo k) (hi k) :=
      mem_Ioc.mpr ⟨by omega,(mem_Icc.mp (hmem k i hilen)).2⟩
    exact (show (i : ℤ) ≤ stop π k s₀ u₀-lo k ↔ lo k+(i : ℤ) ≤ stop π k s₀ u₀ by omega).trans
      (lastPassing_survival _ hz hnest)
  let q (t i j : ℕ) := 𝔼 π : Orders, if i ≤ X π ∧ j+1 ≤ Y π t then (1 : ℝ) else 0
  let weight : Orders → ℝ := fun _ => (Fintype.card (Orders) : ℝ)⁻¹
  have unif (F : Orders → ℝ) : (∑ π, weight π*F π) = 𝔼 π, F π := by
    rw [Fintype.expect_eq_sum_div_card, ← mul_sum]
    simp [div_eq_mul_inv, mul_comm]
  have marginal (j : ℕ) : q 0 0 j = ∑ π, weight π*(if j+1 ≤ R π then (1 : ℝ) else 0) := by
    rw [unif]
    by_cases hj : j+1 ≤ len b
    · let z := lo b+(j+1 : ℕ)
      have hz := hmem b (j+1) hj
      obtain ⟨hi,hI',ho,hO'⟩ := fit₂ (lo a) (hbot a) z hz
      have hi' : s (lo a)+(((b*K : ℕ) : ℤ)+z).toNat ≤ m := by omega
      have ho' : u (lo a)+(((b*g : ℕ) : ℤ)-z).toNat ≤ N := by omega
      simp only [q,Nat.zero_le,true_and,Y,R,Nat.cast_zero,add_zero]
      have hy (π : Orders) := hsurvive π b (s (lo a)) (u (lo a)) (j+1)
        (by omega) hj (hn π b _ _ (fit₂ (lo a) (hbot a)))
      have hr' (π : Orders) := hsurvive π b 0 0 (j+1) (by omega) hj (hn π b 0 0 fit₀)
      simp_rw [hy,hr']
      let f (I : Row m) (O : Row N) := if test b (I.map inside ∪ O.map outside) then (1 : ℝ) else 0
      simp only [T,chainBlock,σ,τ,orderInterval,← map_map]
      let na := (((b*K : ℕ) : ℤ)+z).toNat
      let nb := (((b*g : ℕ) : ℤ)-z).toNat
      change (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), f (orderInterval π.1.toEmbedding (s (lo a)) na)
        (orderInterval π.2.toEmbedding (u (lo a)) nb)) =
        𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), f (orderInterval π.1.toEmbedding 0 na)
          (orderInterval π.2.toEmbedding 0 nb)
      simp only [← univ_product_univ,expect_product]
      have hb₀ : 0+nb ≤ N := by dsimp [nb]; omega
      have hb₁ : u (lo a)+nb ≤ N := ho'
      simp_rw [ordered_interval_marginal hb₁,ordered_interval_marginal hb₀]
      simp_rw [expect_comm (s := (univ : Finset (Equiv.Perm (Fin m))))
        (t := (univ : Finset (Equiv.Perm (Fin N))))]
      have ha₀ : 0+na ≤ m := by dsimp [na]; omega
      have ha₁ : s (lo a)+na ≤ m := hi'
      refine expect_congr rfl fun ρ _ => ?_
      exact (ordered_interval_marginal ha₁ (fun I => f I (orderPrefix ρ.toEmbedding nb))).trans
        (ordered_interval_marginal ha₀ (fun I => f I (orderPrefix ρ.toEmbedding nb))).symm
    · have hy (π : Orders) : ¬ j+1 ≤ Y π 0 := by
        have ht := hbound π b (s (lo a+0)) (u (lo a+0))
        change Y π 0 ≤ len b at ht
        omega
      have hr' (π : Orders) : ¬ j+1 ≤ R π := by
        have ht : R π ≤ len b := hbound π b 0 0
        omega
      simp only [q,Nat.zero_le,true_and,hy,hr',ite_false,Fintype.expect_const]
  have hsum := greedy_mean_fixed_start weight X R Y (len a) (len b)
    (fun π => hbound π a 0 0) (fun π t => hbound π b _ _) (fun π => hbound π b 0 0)
    q (fun t i j => (unif _).symm) marginal
  simp only [unif] at hsum
  have point (i j : ℕ) (hi : i ∈ range (len a)) (hj : j ∈ range (len b)) :
      |q (i+1) (i+1) j-q i (i+1) j| ≤ 230/(((a+b : ℕ) : ℝ)*K) := by
    let z := lo a+(i+1 : ℕ)
    let w := lo b+(j+1 : ℕ)
    have hi' : i+1 ≤ len a := mem_range.mp hi
    have hj' : j+1 ≤ len b := mem_range.mp hj
    have hz : z ∈ Ioc (-(a : ℤ)*M) ((a : ℤ)*L) :=
      mem_Ioc.mpr ⟨by dsimp [z,lo]; omega,(mem_Icc.mp (hmem a _ hi')).2⟩
    have hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L) := hmem b _ hj'
    let P (I : Row m) (O : Row N) := test a (I.map inside ∪ O.map outside)
    let Q (I : Row m) (O : Row N) := test b (I.map inside ∪ O.map outside)
    have h := merger_overlap_at_rank r a b K g L M m N ha hb hK hab hba
      hrows hLM hMK hMg hI hO z w hz hw P Q
    let x := s z
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let o := u z
    let v := (((b*g : ℕ) : ℤ)-w).toNat
    let f (I : Row m) (O : Row N) := if P I O then (1 : ℝ) else 0
    let F (I : Row m) (O : Row N) := if Q I O then (1 : ℝ) else 0
    let H (k : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding o) *
        F (orderInterval π.toEmbedding (x-k) y) (orderInterval τ.toEmbedding (o+k) v)
    have hroot (p : ℝ) : Real.sqrt (p*(1-p)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [sq_nonneg (p-1/2)]⟩
    have hH : |H 0-H 1| ≤ 230/(((a+b : ℕ) : ℝ)*K) :=
      h.trans ((mul_le_of_le_one_right (by positivity) (hroot _)).trans
        (mul_le_of_le_one_right (by positivity) (hroot _)))
    have hx (π : Orders) :=
      hsurvive π a 0 0 (i+1) (by omega) hi' (hn π a 0 0 fit₁)
    have hy (π : Orders) (t : ℕ) (ht : t ≤ len a) :=
      hsurvive π b (s (lo a+t)) (u (lo a+t)) (j+1) (by omega) hj'
        (hn π b _ _ (fit₂ _ (hmem a t ht)))
    have he (t k : ℕ) (ht : t ≤ len a) (hs : s (lo a+t) = x-k)
        (hu : u (lo a+t) = o+k) : q t (i+1) j = H k := by
      have hx' (π : Orders) : i+1 ≤ X π ↔ T π a 0 0 z := hx π
      have hy' (π : Orders) : j+1 ≤ Y π t ↔ T π b (s (lo a+t)) (u (lo a+t)) w := hy π t ht
      simp only [q,hx',hy',hs,hu,H]
      rw [← univ_product_univ,expect_product]
      refine expect_congr rfl fun π _ => expect_congr rfl fun ρ _ => ?_
      simp only [T,σ,τ,chainBlock,orderPrefix,orderInterval,← map_map,Nat.zero_le,true_and,zero_add]
      let PA := P (orderPrefix π.toEmbedding x) (orderPrefix ρ.toEmbedding o)
      let QB := Q (orderInterval π.toEmbedding (x-k) y) (orderInterval ρ.toEmbedding (o+k) v)
      change (if PA ∧ QB then (1 : ℝ) else 0) = (if PA then 1 else 0) * (if QB then 1 else 0)
      by_cases hp : PA <;> by_cases hq : QB <;> simp [hp,hq]
    have hs : s (lo a+i) = x-1 := by dsimp [x,s,z]; omega
    have hu : u (lo a+i) = o+1 := by
      have hn := (fit₁ z (hmem a (i+1) hi')).2.2.1
      dsimp [o,u,z] at hn ⊢
      omega
    rw [he (i+1) 0 hi' (by simp [x,z]) (by simp [o,z]),he i 1 (by omega) hs hu]
    exact hH
  have hC : 0 ≤ 230/(((a+b : ℕ) : ℝ)*K) := by positivity
  have htriangle : |∑ j ∈ range (len b), ∑ i ∈ range (len a),
      (q (i+1) (i+1) j-q i (i+1) j)| ≤
      (len a : ℝ)*(len b : ℝ)*(230/(((a+b : ℕ) : ℝ)*K)) := by
    calc
      _ ≤ ∑ j ∈ range (len b), ∑ i ∈ range (len a), |q (i+1) (i+1) j-q i (i+1) j| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ _ ∈ range (len b), ∑ _ ∈ range (len a), 230/(((a+b : ℕ) : ℝ)*K) :=
        sum_le_sum fun j hj => sum_le_sum fun i hi => point i j hi hj
      _ = _ := by simp only [sum_const, card_range,nsmul_eq_mul]; ring
  have hmean := (abs_le.mp htriangle).1
  rw [← hsum] at hmean
  have hxreal (π : Orders) : (X π : ℝ) = (stop π a 0 0 : ℝ)-(lo a : ℝ) := by
    exact_mod_cast hcast π a 0 0
  have hrreal (π : Orders) : (R π : ℝ) = (stop π b 0 0 : ℝ)-(lo b : ℝ) := by
    exact_mod_cast hcast π b 0 0
  have hstart (π : Orders) : lo a+(X π : ℤ) = stop π a 0 0 := by
    change lo a+((stop π a 0 0-lo a).toNat : ℤ) = _
    rw [hcast]
    ring
  have hgreedy (π : Orders) :
      ((greedy π).1+(greedy π).2 : ℤ) = stop π a 0 0+stop π b (s (stop π a 0 0)) (u (stop π a 0 0)) := by
    simp only [greedy,greedyRankCutoffs,← chainBlock_zero (σ π) (τ π)]
    change min (stop π a 0 0) (hi a)+_ = _
    rw [min_eq_left (lastPassing_bounds (hclip a) (T π a 0 0)).2]
    change stop π a 0 0+min (stop π b _ _) (hi b) = _
    rw [min_eq_left (lastPassing_bounds (hclip b) (T π b _ _)).2]
  have hxyreal (π : Orders) : (X π : ℝ)+Y π (X π) =
      (((greedy π).1+(greedy π).2 : ℤ) : ℝ)-(lo a : ℝ)-(lo b : ℝ) := by
    have h₁ := hcast π a 0 0
    have h₂ : (Y π (X π) : ℤ) = stop π b (s (stop π a 0 0)) (u (stop π a 0 0))-lo b := by
      change ((stop π b (s (lo a+(X π : ℤ))) (u (lo a+(X π : ℤ)))-lo b).toNat : ℤ) = _
      rw [hstart,hcast]
    have ht : (X π : ℤ)+Y π (X π) = ((greedy π).1+(greedy π).2 : ℤ)-lo a-lo b := by
      rw [hgreedy,h₂]
      change ((stop π a 0 0-lo a).toNat : ℤ)+_ = _
      rw [h₁]
      ring
    exact_mod_cast ht
  simp_rw [hxyreal,hxreal,hrreal] at hmean
  simp only [expect_sub_distrib,Fintype.expect_const] at hmean
  have herr : (len a : ℝ)*(len b : ℝ)*(230/(((a+b : ℕ) : ℝ)*K)) ≤
      ((a+b : ℕ) : ℝ)*(230*(M : ℝ)^2/K) := by
    have hwidth : (M : ℝ)+L ≤ 2*M := by exact_mod_cast (by omega : M+L ≤ 2*M)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ)+L) hwidth 2
    have hs : 4*(a : ℝ)*b ≤ ((a : ℝ)+b)^2 := by nlinarith only [sq_nonneg ((a : ℝ)-b)]
    rw [show ((a+b : ℕ) : ℝ)*(230*(M : ℝ)^2/K) =
      ((a : ℝ)+b)^2 * (M : ℝ)^2 * (230/(((a+b : ℕ) : ℝ)*K)) by
      push_cast
      field_simp]
    apply mul_le_mul_of_nonneg_right _ hC
    simp only [len,Nat.cast_mul,Nat.cast_add]
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (a : ℝ)*b by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg (M : ℝ))
    nlinarith only [h₁,h₂]
  linarith only [hmean,herr]

end WindowTree
