module

public import Joined.Tree.DesignatedCappedBlock
public import Joined.Tree.GreedyRankMean
public import Joined.Tree.MergerRankSizes

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

private theorem cutoff_index_cast {lo hi : ℤ} (P : ℤ → Prop) (h : lo ≤ hi) :
    ((lastPassing lo hi P-lo).toNat : ℤ) = lastPassing lo hi P-lo :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (lastPassing_bounds h P).1)

set_option maxHeartbeats 900000 in
/-- Below completion the actual designated greedy merger pays a
uniform per-row error. Both tests keep their own prescribed recipients
and both free outside baselines enter the order geometry. -/
theorem designated_ordered_clipped_mean {m N n r a b : ℕ}
    (A : CompletedOrderData m N n) (R S : Row n) (test : Bool → Row n → Prop)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g) :
    let Orders := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let rows (c : Bool) := if c then a else b
    let free (c : Bool) := rows c*A.g-(if c then R.card else S.card)
    let lo (c : Bool) := -(rows c : ℤ)*A.M
    let hi (c : Bool) := (rows c : ℤ)*A.L
    let σ (π : Orders) := π.1.toEmbedding.trans A.inside
    let τ (π : Orders) := π.2.toEmbedding.trans A.outside
    let T (π : Orders) c s₀ u₀ (z : ℤ) :=
      test c (chainBlock (σ π) (τ π) s₀ u₀ (rows c*A.K) (free c) z)
    let stop (π : Orders) c s₀ u₀ := lastPassing (lo c) (hi c) (T π c s₀ u₀)
    let greedy (π : Orders) := greedyRankCutoffs (σ π) (τ π) (a*A.K) (free true) (b*A.K) (free false)
      (lo true) (hi true) (hi true) (lo false) (hi false) (hi false) (test true) (test false)
    (∀ (π : Orders) (c : Bool) (s₀ u₀ : ℕ),
      (∀ z ∈ Icc (lo c) (hi c), 0 ≤ ((rows c*A.K : ℕ) : ℤ)+z ∧ (s₀ : ℤ)+((rows c*A.K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ (free c : ℤ)-z ∧ (u₀ : ℤ)+(free c : ℤ)-z ≤ N) →
      ∀ z t, lo c < z → z ≤ t → t ≤ hi c → T π c s₀ u₀ t → T π c s₀ u₀ z) →
    (𝔼 π, (stop π true 0 0 : ℝ))+(𝔼 π, (stop π false 0 0 : ℝ)) ≤
      (𝔼 π, (((greedy π).1+(greedy π).2 : ℤ) : ℝ))+
        ((a+b : ℕ) : ℝ)*(230*(A.M : ℝ)^2/A.K) := by
  intro Orders rows free lo hi σ τ T stop greedy hn
  let len (c : Bool) := rows c*(A.M+A.L)
  have hlen (k : Bool) : lo k+(len k : ℤ) = hi k := by
    dsimp only [len,lo,hi]
    push_cast
    ring
  have hclip (k : Bool) : lo k ≤ hi k := by
    rw [← hlen]
    omega
  let s (z : ℤ) := (((a*A.K : ℕ) : ℤ)+z).toNat
  let u (z : ℤ) := ((free true : ℤ)-z).toNat
  let X (π : Orders) := (stop π true 0 0-lo true).toNat
  let Y (π : Orders) (i : ℕ) :=
    (stop π false (s (lo true+i)) (u (lo true+i))-lo false).toNat
  let Zref (π : Orders) := (stop π false 0 0-lo false).toNat
  have hcast (π k s₀ u₀) : ((stop π k s₀ u₀-lo k).toNat : ℤ) =
      stop π k s₀ u₀-lo k := cutoff_index_cast _ (hclip k)
  have hbound (π k s₀ u₀) : (stop π k s₀ u₀-lo k).toNat ≤ len k := by
    apply Int.ofNat_le.mp
    rw [hcast]
    have h := (lastPassing_bounds (hclip k) (T π k s₀ u₀)).2
    change stop π k s₀ u₀ ≤ hi k at h
    rw [← hlen k] at h
    omega
  obtain ⟨fit₁,fit₀,fit₂⟩ := designated_capped_block_room A R S hrows hLM hMK hMg hI hO hrg hR hS
  have hbot (k : Bool) : lo k ∈ Icc (lo k) (hi k) := mem_Icc.mpr ⟨le_rfl,hclip k⟩
  have hmem (k : Bool) (i : ℕ) (hidx : i ≤ len k) : lo k+(i : ℤ) ∈ Icc (lo k) (hi k) := by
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
  have marginal (j : ℕ) : q 0 0 j = ∑ π, weight π*(if j+1 ≤ Zref π then (1 : ℝ) else 0) := by
    rw [unif]
    by_cases hj : j+1 ≤ len false
    · let z := lo false+(j+1 : ℕ)
      have hz := hmem false (j+1) hj
      obtain ⟨hi,hI',ho,hO'⟩ := fit₂ (lo true) (hbot true) z hz
      change 0 ≤ ((b*A.K : ℕ) : ℤ)+z at hi
      change ((((a*A.K : ℕ) : ℤ)+lo true).toNat : ℤ)+((b*A.K : ℕ) : ℤ)+z ≤ m at hI'
      change 0 ≤ (free false : ℤ)-z at ho
      change (((free true : ℤ)-lo true).toNat : ℤ)+(free false : ℤ)-z ≤ N at hO'
      have hi' : s (lo true)+(((b*A.K : ℕ) : ℤ)+z).toNat ≤ m := by dsimp only [s]; omega
      have ho' : u (lo true)+((free false : ℤ)-z).toNat ≤ N := by dsimp only [u]; omega
      simp only [q,Nat.zero_le,true_and,Y,Zref,Nat.cast_zero,add_zero]
      have hy (π : Orders) := hsurvive π false (s (lo true)) (u (lo true)) (j+1)
        (by omega) hj (hn π false _ _ (fit₂ (lo true) (hbot true)))
      have hr' (π : Orders) := hsurvive π false 0 0 (j+1) (by omega) hj (hn π false 0 0 fit₀)
      simp_rw [hy,hr']
      let f (I : Row m) (O : Row N) := if test false (I.map A.inside ∪ O.map A.outside) then (1 : ℝ) else 0
      simp only [T,chainBlock,σ,τ,orderInterval,← map_map]
      let na := (((b*A.K : ℕ) : ℤ)+z).toNat
      let nb := ((free false : ℤ)-z).toNat
      change (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), f (orderInterval π.1.toEmbedding (s (lo true)) na)
        (orderInterval π.2.toEmbedding (u (lo true)) nb)) =
        𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), f (orderInterval π.1.toEmbedding 0 na)
          (orderInterval π.2.toEmbedding 0 nb)
      simp only [← univ_product_univ,expect_product]
      have hb₀ : 0+nb ≤ N := by dsimp [nb]; omega
      have hb₁ : u (lo true)+nb ≤ N := ho'
      simp_rw [ordered_interval_marginal hb₁,ordered_interval_marginal hb₀]
      simp_rw [expect_comm (s := (univ : Finset (Equiv.Perm (Fin m))))
        (t := (univ : Finset (Equiv.Perm (Fin N))))]
      have ha₀ : 0+na ≤ m := by dsimp [na]; omega
      have ha₁ : s (lo true)+na ≤ m := hi'
      refine expect_congr rfl fun ρ _ => ?_
      exact (ordered_interval_marginal ha₁ (fun I => f I (orderPrefix ρ.toEmbedding nb))).trans
        (ordered_interval_marginal ha₀ (fun I => f I (orderPrefix ρ.toEmbedding nb))).symm
    · have hy (π : Orders) : ¬ j+1 ≤ Y π 0 := by
        have ht := hbound π false (s (lo true+0)) (u (lo true+0))
        change Y π 0 ≤ len false at ht
        omega
      have hr' (π : Orders) : ¬ j+1 ≤ Zref π := by
        have ht : Zref π ≤ len false := hbound π false 0 0
        omega
      simp only [q,Nat.zero_le,true_and,hy,hr',ite_false,Fintype.expect_const]
  have hsum := greedy_mean_fixed_start weight X Zref Y (len true) (len false)
    (fun π => hbound π true 0 0) (fun π t => hbound π false _ _) (fun π => hbound π false 0 0)
    q (fun t i j => (unif _).symm) marginal
  simp only [unif] at hsum
  have point (i j : ℕ) (hi : i ∈ range (len true)) (hj : j ∈ range (len false)) :
      |q (i+1) (i+1) j-q i (i+1) j| ≤ 230/(((a+b : ℕ) : ℝ)*A.K) := by
    let z := lo true+(i+1 : ℕ)
    let w := lo false+(j+1 : ℕ)
    have hi' : i+1 ≤ len true := mem_range.mp hi
    have hj' : j+1 ≤ len false := mem_range.mp hj
    have hz : z ∈ Ioc (-(a : ℤ)*A.M) ((a : ℤ)*A.L) :=
      mem_Ioc.mpr ⟨by change lo true < lo true+((i+1 : ℕ) : ℤ); omega,(mem_Icc.mp (hmem true _ hi')).2⟩
    have hw : w ∈ Icc (-(b : ℤ)*A.M) ((b : ℤ)*A.L) := hmem false _ hj'
    let P (I : Row m) (O : Row N) := test true (I.map A.inside ∪ O.map A.outside)
    let Q (I : Row m) (O : Row N) := test false (I.map A.inside ∪ O.map A.outside)
    have h := designated_merger_overlap_at_rank r a b A.K A.g A.L A.M m N R.card S.card ha hb hK hab hba
      hrows hLM hMK hMg hI hO hrg hR hS z w (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩) hw P Q
    let x := s z
    let y := (((b*A.K : ℕ) : ℤ)+w).toNat
    let o := u z
    let v := ((free false : ℤ)-w).toNat
    let f (I : Row m) (O : Row N) := if P I O then (1 : ℝ) else 0
    let F (I : Row m) (O : Row N) := if Q I O then (1 : ℝ) else 0
    let H (k : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding o) *
        F (orderInterval π.toEmbedding (x-k) y) (orderInterval τ.toEmbedding (o+k) v)
    have hroot (p : ℝ) : Real.sqrt (p*(1-p)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [sq_nonneg (p-1/2)]⟩
    have hH : |H 0-H 1| ≤ 230/(((a+b : ℕ) : ℝ)*A.K) :=
      h.trans ((mul_le_of_le_one_right (by positivity) (hroot _)).trans
        (mul_le_of_le_one_right (by positivity) (hroot _)))
    have hx (π : Orders) :=
      hsurvive π true 0 0 (i+1) (by omega) hi' (hn π true 0 0 fit₁)
    have hy (π : Orders) (t : ℕ) (ht : t ≤ len true) :=
      hsurvive π false (s (lo true+t)) (u (lo true+t)) (j+1) (by omega) hj'
        (hn π false _ _ (fit₂ _ (hmem true t ht)))
    have he (t k : ℕ) (ht : t ≤ len true) (hs : s (lo true+t) = x-k)
        (hu : u (lo true+t) = o+k) : q t (i+1) j = H k := by
      have hx' (π : Orders) : i+1 ≤ X π ↔ T π true 0 0 z := hx π
      have hy' (π : Orders) : j+1 ≤ Y π t ↔ T π false (s (lo true+t)) (u (lo true+t)) w := hy π t ht
      simp only [q,hx',hy',hs,hu,H]
      rw [← univ_product_univ,expect_product]
      refine expect_congr rfl fun π _ => expect_congr rfl fun ρ _ => ?_
      simp only [T,σ,τ,chainBlock,orderPrefix,orderInterval,← map_map,Nat.zero_le,true_and,zero_add]
      let PA := P (orderPrefix π.toEmbedding x) (orderPrefix ρ.toEmbedding o)
      let QB := Q (orderInterval π.toEmbedding (x-k) y) (orderInterval ρ.toEmbedding (o+k) v)
      change (if PA ∧ QB then (1 : ℝ) else 0) = (if PA then 1 else 0) * (if QB then 1 else 0)
      by_cases hp : PA <;> by_cases hq : QB <;> simp [hp,hq]
    have hs : s (lo true+i) = x-1 := by dsimp [x,s,z,rows]; omega
    have hu : u (lo true+i) = o+1 := by
      have hn := (fit₁ z (hmem true (i+1) hi')).2.2.1
      dsimp [o,u,z,free,rows] at hn ⊢
      omega
    rw [he (i+1) 0 hi' (by simp [x,z]) (by simp [o,z]),he i 1 (by omega) hs hu]
    exact hH
  have hC : 0 ≤ 230/(((a+b : ℕ) : ℝ)*A.K) := by positivity
  have htriangle : |∑ j ∈ range (len false), ∑ i ∈ range (len true),
      (q (i+1) (i+1) j-q i (i+1) j)| ≤
      (len true : ℝ)*(len false : ℝ)*(230/(((a+b : ℕ) : ℝ)*A.K)) := by
    calc
      _ ≤ ∑ j ∈ range (len false), ∑ i ∈ range (len true), |q (i+1) (i+1) j-q i (i+1) j| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ _ ∈ range (len false), ∑ _ ∈ range (len true), 230/(((a+b : ℕ) : ℝ)*A.K) :=
        sum_le_sum fun j hj => sum_le_sum fun i hi => point i j hi hj
      _ = _ := by simp only [sum_const, card_range,nsmul_eq_mul]; ring
  have hmean := (abs_le.mp htriangle).1
  rw [← hsum] at hmean
  have hxreal (π : Orders) : (X π : ℝ) = (stop π true 0 0 : ℝ)-(lo true : ℝ) := by
    exact_mod_cast hcast π true 0 0
  have hrreal (π : Orders) : (Zref π : ℝ) = (stop π false 0 0 : ℝ)-(lo false : ℝ) := by
    exact_mod_cast hcast π false 0 0
  have hstart (π : Orders) : lo true+(X π : ℤ) = stop π true 0 0 := by
    change lo true+((stop π true 0 0-lo true).toNat : ℤ) = _
    rw [hcast]
    ring
  have hgreedy (π : Orders) :
      ((greedy π).1+(greedy π).2 : ℤ) = stop π true 0 0+stop π false (s (stop π true 0 0)) (u (stop π true 0 0)) := by
    simp only [greedy,greedyRankCutoffs,← chainBlock_zero (σ π) (τ π)]
    change min (stop π true 0 0) (hi true)+_ = _
    have hx : min (stop π true 0 0) (hi true) = stop π true 0 0 :=
      min_eq_left (lastPassing_bounds (hclip true) (T π true 0 0)).2
    have hx' : min (lastPassing (lo true) (hi true) (fun z =>
        test true (chainBlock (σ π) (τ π) 0 0 (a*A.K) (free true) z))) (hi true) =
          stop π true 0 0 := hx
    rw [hx',hx]
    change stop π true 0 0+min (stop π false _ _) (hi false) = _
    rw [min_eq_left (lastPassing_bounds (hclip false) (T π false _ _)).2]
  have hxyreal (π : Orders) : (X π : ℝ)+Y π (X π) =
      (((greedy π).1+(greedy π).2 : ℤ) : ℝ)-(lo true : ℝ)-(lo false : ℝ) := by
    have h₁ := hcast π true 0 0
    have h₂ : (Y π (X π) : ℤ) = stop π false (s (stop π true 0 0)) (u (stop π true 0 0))-lo false := by
      change ((stop π false (s (lo true+(X π : ℤ))) (u (lo true+(X π : ℤ)))-lo false).toNat : ℤ) = _
      rw [hstart,hcast]
    have ht : (X π : ℤ)+Y π (X π) = ((greedy π).1+(greedy π).2 : ℤ)-lo true-lo false := by
      rw [hgreedy,h₂]
      change ((stop π true 0 0-lo true).toNat : ℤ)+_ = _
      rw [h₁]
      ring
    exact_mod_cast ht
  simp_rw [hxyreal,hxreal,hrreal] at hmean
  simp only [expect_sub_distrib,Fintype.expect_const] at hmean
  have herr : (len true : ℝ)*(len false : ℝ)*(230/(((a+b : ℕ) : ℝ)*A.K)) ≤
      ((a+b : ℕ) : ℝ)*(230*(A.M : ℝ)^2/A.K) := by
    have hwidth : (A.M : ℝ)+A.L ≤ 2*A.M := by exact_mod_cast (by omega : A.M+A.L ≤ 2*A.M)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (A.M : ℝ)+A.L) hwidth 2
    have hs : 4*(a : ℝ)*b ≤ ((a : ℝ)+b)^2 := by nlinarith only [sq_nonneg ((a : ℝ)-b)]
    rw [show ((a+b : ℕ) : ℝ)*(230*(A.M : ℝ)^2/A.K) =
      ((a : ℝ)+b)^2 * (A.M : ℝ)^2 * (230/(((a+b : ℕ) : ℝ)*A.K)) by
      push_cast
      field_simp]
    apply mul_le_mul_of_nonneg_right _ hC
    simp only [len,rows,Bool.false_eq_true, ite_true, ite_false,Nat.cast_mul,Nat.cast_add]
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (a : ℝ)*b by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg (A.M : ℝ))
    nlinarith only [h₁,h₂]
  linarith only [hmean,herr]

end WindowTree
