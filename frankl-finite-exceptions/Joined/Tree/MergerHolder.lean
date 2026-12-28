module

public import Mathlib.Analysis.MeanInequalities
public import Joined.OverlapLift
public import Joined.Tree.MergerSurvivalSpread

@[expose] public section

open Finset Window WindowSlices
open scoped BigOperators

namespace WindowTree

private theorem expect_abs_holder {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    |𝔼 x ∈ S, f x*g x| ≤ (𝔼 x ∈ S, |f x|^p)^(1/p : ℝ) *
      (𝔼 x ∈ S, |g x|^q)^(1/q : ℝ) := by
  by_cases hS : S.Nonempty
  · have hN : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun x => |f x|) (g := fun x => |g x|)
      hpq (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    have hinv : 1/p+1/q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    apply (abs_expect_le _ _).trans
    simp only [abs_mul,expect_eq_sum_div_card]
    calc
      _ ≤ ((∑ x ∈ S, |f x|^p)^(1/p : ℝ)*(∑ x ∈ S, |g x|^q)^(1/q : ℝ))/(S.card : ℝ) :=
        div_le_div_of_nonneg_right hH hN.le
      _ = _ := by
        rw [Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hN.le,
          Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hN.le,
          div_mul_div_comm, ← Real.rpow_add hN,hinv,Real.rpow_one]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS,Real.zero_rpow,
      hpq.pos.ne',hpq.symm.pos.ne']

private theorem normalized_overlap_power {m a b : ℕ} (hab : a ≤ 6*b) (hba : b ≤ 6*a)
    (hsize : 5*(a+b) ≤ 4*m) (hlarge : 7000 ≤ a+b) (g : Row m → ℝ) :
    (𝔼 X ∈ slice m a,
      |(𝔼 Y ∈ overlapSlice X b 1, g Y)-(𝔼 Y ∈ overlapSlice X b 0, g Y)|^(256/127 : ℝ))^(127/256 : ℝ) ≤
      (1000000/((a : ℝ)+b))*(𝔼 Y ∈ slice m b, |g Y|^(256/127 : ℝ))^(127/256 : ℝ) := by
  have h := overlap_pnorm_gain hab hba hsize hlarge g
  unfold weightedPNorm at h
  rw [uniform_rank_sum,uniform_rank_sum] at h
  norm_num [Window.slice,overlapSlice,rowOverlapSlice] at h ⊢
  exact h

/-- The one-overlap comparison at the two conjugate exponents needed
for the first-difference term in the completed-group power estimate. -/
theorem occupancy_merger_holder {m a b : ℕ}
    (X Y U V : Row m) (hX : X ∈ slice m a) (hY : Y ∈ slice m b)
    (hU : U ∈ slice m a) (hV : V ∈ slice m b)
    (hXY : (X ∩ Y).card = 1) (hUV : (U ∩ V).card = 0)
    (hab : a ≤ 6*b) (hba : b ≤ 6*a) (hsize : 5*(a+b) ≤ 4*m) (hlarge : 7000 ≤ a+b)
    (f g : Row m → ℝ) (c d : ℝ) :
    let S j := (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j)
    |(𝔼 P ∈ S 1, f P.1*g P.2)-(𝔼 P ∈ S 0, f P.1*g P.2)| ≤
      (1000000/((a : ℝ)+b)) *
        (𝔼 A ∈ slice m a, |f A-c|^(256/129 : ℝ))^(129/256 : ℝ) *
        (𝔼 B ∈ slice m b, |g B-d|^(256/127 : ℝ))^(127/256 : ℝ) := by
  intro S
  have ham : a ≤ m := by rw [← (mem_powersetCard.mp hX).2]; exact card_finset_fin_le _
  rw [occupancy_product_unchanged_by_centering X Y U V hX hY hU hV hXY hUV f g c d]
  let F := fun x => f x-c
  let G := fun x => g x-d
  let D := fun x => (𝔼 y ∈ overlapSlice x b 1, G y)-(𝔼 y ∈ overlapSlice x b 0, G y)
  change |(𝔼 P ∈ S 1, F P.1*G P.2)-(𝔼 P ∈ S 0, F P.1*G P.2)| ≤ _
  rw [occupancy_pair_conditional ham,occupancy_pair_conditional ham,← expect_sub_distrib]
  simp_rw [← mul_expect,← mul_sub]
  change |𝔼 x ∈ slice m a, F x*D x| ≤ _
  have hpq : (256/129 : ℝ).HolderConjugate (256/127) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 256/129)]
    norm_num
  have h := expect_abs_holder (slice m a) F D hpq
  have ho := normalized_overlap_power hab hba hsize hlarge G
  have hF : 0 ≤ (𝔼 A ∈ slice m a, |F A|^(256/129 : ℝ))^(129/256 : ℝ) := by positivity
  norm_num [one_div] at h
  change (𝔼 x ∈ slice m a, |D x|^(256/127 : ℝ))^(127/256 : ℝ) ≤ _ at ho
  calc
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left ho hF
    _ = _ := by dsimp only [F,G]; ring


/-- On finite uniform rows the centered indicator power of order
at least one is bounded by twice its survival variance. -/
theorem centered_passing_power {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    (P : Ω → Prop) [DecidablePred P] (u : ℝ) (hu : 1 ≤ u) :
    let f (x : Ω) := if P x then (1 : ℝ) else 0
    let p := 𝔼 x ∈ S, f x
    (𝔼 x ∈ S, |f x-p|^u) ≤ 2*(p*(1-p)) := by
  intro f p
  have hp₀ : 0 ≤ p := expect_nonneg fun _ _ => by dsimp only [f]; split <;> norm_num
  have hp₁ : p ≤ 1 := (expect_le_expect (g := fun _ => (1 : ℝ))
    fun _ _ => by dsimp only [f]; split <;> norm_num).trans_eq (expect_const hS _)
  have hr (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : t^u ≤ t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht₀ ht₁ (by norm_num : (0 : ℝ) ≤ 1) hu
  have he (x : Ω) : |f x-p|^u ≤ f x*(1-p)+(1-f x)*p := by
    dsimp only [f]
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr hp₁)]
      simpa using hr (1-p) (by linarith) (by linarith)
    · simp only [zero_sub,abs_neg,abs_of_nonneg hp₀,zero_mul,sub_zero,one_mul,zero_add]
      exact hr p hp₀ hp₁
  refine (expect_le_expect fun x _ => he x).trans_eq ?_
  simp only [expect_add_distrib,← expect_mul,expect_sub_distrib,expect_const hS]
  change p*(1-p)+(1-p)*p = _
  ring

set_option maxHeartbeats 900000 in
private theorem product_orbit_survival_holder {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hbd : b+d ≤ N)
    (hsize : 5*(a+c) ≤ 4*m) (hab : a ≤ 6*c) (hba : c ≤ 6*a) (hlarge : 7000 ≤ a+c)
    (P Q : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] [∀ X, DecidablePred (Q X)] :
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let g (X : Row m) (Y : Row N) := if Q X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m a, 𝔼 Y ∈ slice N b, f X Y
    let q := 𝔼 X ∈ slice m c, 𝔼 Y ∈ slice N d, g X Y
    let I (j : ℕ) := (slice m a ×ˢ slice m c).filter (fun X => (X.1 ∩ X.2).card = j)
    let O := (slice N b ×ˢ slice N d).filter (fun Y => (Y.1 ∩ Y.2).card = 0)
    let B (j : ℕ) := 𝔼 Y ∈ O, 𝔼 X ∈ I j, f X.1 Y.1*g X.2 Y.2
    |B 1-B 0| ≤ (1000000/((a : ℝ)+c))*
      (2*(p*(1-p)))^(129/256 : ℝ)*(2*(q*(1-q)))^(127/256 : ℝ) := by
  intro f g p q I O B
  have hac : a+c ≤ m := by omega
  dsimp only [B]
  rw [← expect_sub_distrib]
  let U := orderPrefix (Function.Embedding.refl (Fin m)) a
  let V := orderInterval (Function.Embedding.refl (Fin m)) a c
  let W := orderInterval (Function.Embedding.refl (Fin m)) (a-1) c
  have hU : U ∈ slice m a := mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hV : V ∈ slice m c := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hac⟩
  have hW : W ∈ slice m c := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hUV : (U∩V).card = 0 :=
    card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (orderPrefix_interval _ a c).2)
  have hUW : (U∩W).card = 1 := by
    dsimp only [U,W]
    have h := greedy_inside_one_overlap (Function.Embedding.refl (Fin m)) (a-1) c (by omega) hc
    rw [Nat.sub_add_cancel ha] at h
    rw [h,card_singleton]
  let A (Y : Row N × Row N) := (𝔼 X ∈ slice m a, |f X Y.1-p|^(256/129 : ℝ))^(129/256 : ℝ)
  let C (Y : Row N × Row N) := (𝔼 X ∈ slice m c, |g X Y.2-q|^(256/127 : ℝ))^(127/256 : ℝ)
  let D := 1000000/((a : ℝ)+c)
  have hpt (Y : Row N × Row N) :
      |(𝔼 X ∈ I 1, f X.1 Y.1*g X.2 Y.2)-(𝔼 X ∈ I 0, f X.1 Y.1*g X.2 Y.2)| ≤ D*A Y*C Y :=
    occupancy_merger_holder U W U V hU hW hU hV hUW hUV hab hba hsize hlarge
      (fun X => f X Y.1) (fun X => g X Y.2) p q
  let U' := orderPrefix (Function.Embedding.refl (Fin N)) b
  let V' := orderInterval (Function.Embedding.refl (Fin N)) b d
  have hU' : U' ∈ slice N b := mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hV' : V' ∈ slice N d := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hUV' : (U'∩V').card = 0 :=
    card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (orderPrefix_interval _ b d).2)
  have hm₁ (F : Row N → ℝ) : (𝔼 Y ∈ O, F Y.1) = 𝔼 Y ∈ slice N b, F Y := by
    rw [← uniform_permuted_occupancy_pair hU' hV' hUV' (fun Y => F Y.1)]
    exact uniform_permuted_row hU' F
  have hm₂ (F : Row N → ℝ) : (𝔼 Y ∈ O, F Y.2) = 𝔼 Y ∈ slice N d, F Y := by
    rw [← uniform_permuted_occupancy_pair hU' hV' hUV' (fun Y => F Y.2)]
    exact uniform_permuted_row hV' F
  have hp : (𝔼 Y ∈ O, |A Y|^(256/129 : ℝ)) ≤ 2*(p*(1-p)) := by
    have he (Y : Row N × Row N) : |A Y|^(256/129 : ℝ) = 𝔼 X ∈ slice m a, |f X Y.1-p|^(256/129 : ℝ) := by
      unfold A
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    simp_rw [he]
    rw [hm₁ (fun Y => 𝔼 X ∈ slice m a, |f X Y-p|^(256/129 : ℝ)),expect_comm]
    have hs : (slice m a ×ˢ slice N b).Nonempty := by
      apply Nonempty.product <;> simp [Window.slice,powersetCard_nonempty] <;> omega
    simpa only [expect_product] using centered_passing_power _ hs (fun x => P x.1 x.2) (256/129) (by norm_num)
  have hq : (𝔼 Y ∈ O, |C Y|^(256/127 : ℝ)) ≤ 2*(q*(1-q)) := by
    have he (Y : Row N × Row N) : |C Y|^(256/127 : ℝ) = 𝔼 X ∈ slice m c, |g X Y.2-q|^(256/127 : ℝ) := by
      unfold C
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    simp_rw [he]
    rw [hm₂ (fun Y => 𝔼 X ∈ slice m c, |g X Y-q|^(256/127 : ℝ)),expect_comm]
    have hs : (slice m c ×ˢ slice N d).Nonempty := by
      apply Nonempty.product <;> simp [Window.slice,powersetCard_nonempty] <;> omega
    simpa only [expect_product] using centered_passing_power _ hs (fun x => Q x.1 x.2) (256/127) (by norm_num)
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun Y => D*A Y*C Y) fun Y _ => hpt Y).trans ?_)
  simp_rw [mul_assoc,← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpq : (256/129 : ℝ).HolderConjugate (256/127) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 256/129)]
    norm_num
  have hh := expect_abs_holder O A C hpq
  norm_num [one_div] at hh
  exact (le_abs_self _).trans (hh.trans (mul_le_mul
    (Real.rpow_le_rpow (by positivity) hp (by norm_num))
    (Real.rpow_le_rpow (by positivity) hq (by norm_num)) (by positivity)
    (Real.rpow_nonneg ((show 0 ≤ 𝔼 Y ∈ O, |A Y|^(256/129 : ℝ) by positivity).trans hp) _)))


private theorem merger_orbit_swap {m a c j : ℕ} (f : Row m × Row m → ℝ) :
    (𝔼 X ∈ (slice m a ×ˢ slice m c).filter (fun X => (X.1∩X.2).card=j), f X) =
      𝔼 X ∈ (slice m c ×ˢ slice m a).filter (fun X => (X.1∩X.2).card=j), f (X.2,X.1) := by
  refine expect_equiv (Equiv.prodComm _ _) (fun z => ?_) (fun _ _ => rfl)
  simp [inter_comm,and_comm]

set_option maxHeartbeats 900000 in
/-- For the actual two-part ordered law, the conjugate powers of the
survival variances control the one-overlap change. The outside overlap
remains zero even at the earlier start. -/
theorem greedy_rank_survival_holder {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hbd : b+1+d ≤ N)
    (hsize : 5*(a+c) ≤ 4*m) (hab : a ≤ 6*c) (hba : c ≤ 6*a) (hlarge : 7000 ≤ a+c)
    (P Q : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] [∀ X, DecidablePred (Q X)] :
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let g (X : Row m) (Y : Row N) := if Q X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m a, 𝔼 Y ∈ slice N b, f X Y
    let q := 𝔼 X ∈ slice m c, 𝔼 Y ∈ slice N d, g X Y
    let H (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b) *
        g (orderInterval π.toEmbedding (a-j) c) (orderInterval τ.toEmbedding (b+j) d)
    let D := 1000000/((a : ℝ)+c)
    let v := 2*(p*(1-p))
    let w := 2*(q*(1-q))
    |H 0-H 1| ≤ D*v^(129/256 : ℝ)*w^(127/256 : ℝ) ∧
      |H 0-H 1| ≤ D*w^(129/256 : ℝ)*v^(127/256 : ℝ) := by
  intro f g p q H D v w
  let I (j : ℕ) := (slice m a ×ˢ slice m c).filter (fun X => (X.1 ∩ X.2).card = j)
  let O := (slice N b ×ˢ slice N d).filter (fun Y => (Y.1 ∩ Y.2).card = 0)
  let B (j : ℕ) := 𝔼 Y ∈ O, 𝔼 X ∈ I j, f X.1 Y.1*g X.2 Y.2
  obtain ⟨h₀,h₁⟩ := greedy_rank_joint_laws ha hc (by omega) hbd f g
  change H 0 = B 0 at h₀
  change H 1 = B 1 at h₁
  rw [h₀,h₁,abs_sub_comm]
  refine ⟨product_orbit_survival_holder ha hc (by omega) hsize hab hba hlarge P Q,?_⟩
  have he (j : ℕ) : B j =
      𝔼 Y ∈ (slice N d ×ˢ slice N b).filter (fun Y => (Y.1 ∩ Y.2).card = 0),
        𝔼 X ∈ (slice m c ×ˢ slice m a).filter (fun X => (X.1 ∩ X.2).card = j),
          g X.1 Y.1*f X.2 Y.2 := by
    dsimp only [B,O,I]
    rw [merger_orbit_swap]
    apply expect_congr rfl
    intro Y _
    rw [merger_orbit_swap]
    exact expect_congr rfl (fun X _ => mul_comm ..)
  rw [he,he]
  have h := product_orbit_survival_holder hc ha (by omega : d+b ≤ N)
    (by omega) hba hab (by omega) Q P
  simpa only [add_comm (c : ℝ) a] using h

end WindowTree
