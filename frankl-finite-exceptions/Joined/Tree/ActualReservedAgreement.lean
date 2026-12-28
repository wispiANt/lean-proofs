module

public import Joined.Tree.ActualFrozenPositionTest
public import Joined.Tree.FrozenConditionalGain
public import Joined.Tree.PrivatePairGainAgreement
public import Joined.Tree.ReservedCutoffSum

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

private theorem prefix_positions_eq_map {m k : ℕ} (hk : k ≤ m) :
    orderInterval (Function.Embedding.refl (Fin m)) 0 k = univ.map (Fin.castLEEmb hk) := by
  ext x
  simp only [orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add,mem_map]
  constructor
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact i.isLt

set_option maxHeartbeats 1650000 in
/-- Two private reserved cutoff sums of one central union agree,
up to four times the actual frozen pair gain and the sum of the
fixed-rank exchange errors over the tested offsets. -/
theorem actual_reserved_cutoff_agreement {m N n : ℕ}
    (A : CompletedOrderData m N n) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hF : Shifted A.family) (hclip : A.L ≤ A.M) (hK : 8*A.M ≤ A.K) (hg : 8*A.M ≤ A.g)
    (hk : 0 < A.K) (hl : 0 < A.g) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hroomI : 2*A.K+4*A.M ≤ m) (hroomO : 2*A.g+4*A.M ≤ N)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hδ : ρ*m ≤ (m : ℝ)-(A.K+A.M : ℕ)) (hε : η*N ≤ (N : ℝ)-(A.g+A.M : ℕ)) :
    let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
    let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
    let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = U)
    let R (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = V)
    let Z := Ioc (-(A.M : ℤ)-A.M) ((A.L : ℤ)+A.L)
    let W (z : ℤ) := ((Icc (max (-(A.M : ℤ)) (z-A.L)) (min (A.L : ℤ) (z+A.M))).card : ℝ)
    let u := 2*Real.sqrt 2/(ρ*Real.sqrt (A.K-A.M : ℕ))+
      2*Real.sqrt 2/(η*Real.sqrt (A.g-A.M : ℕ))
    (𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g), 𝔼 p ∈ S U ×ˢ R V, 𝔼 q ∈ S U ×ˢ R V,
      if reservedCutoffSum A p ≠ reservedCutoffSum A q then (1 : ℝ) else 0) ≤
      (∑ z ∈ Z, (2*(W z*(5*(A.M : ℝ)*u))+2*W z*(4*(A.M : ℝ))*u))+4*A.pairGain := by
  intro I O S R Z W u
  let lo := -(A.M : ℤ)-A.M
  let hi := (A.L : ℤ)+A.L
  let I' (z : ℤ) := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*(A.K : ℤ)+z).toNat
  let O' (z : ℤ) := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*(A.g : ℤ)-z).toNat
  let test := clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)
  let test' (X : Row m) (Y : Row N) := test (X.map A.inside ∪ Y.map A.outside)
  have sizes (z : ℤ) (hz : z ∈ Z) : (2*(A.K : ℤ)+z).toNat ≤ m ∧ (2*(A.g : ℤ)-z).toNat ≤ N := by
    obtain ⟨hzl,hzu⟩ := mem_Ioc.mp hz
    constructor <;> omega
  let F (z : ℤ) (p : OrderPair m N) :=
    if hz : z ∈ Z then @ite ℝ (frozenPairTrial
      ((Fin.castLEEmb (sizes z hz).1).trans (p.1.toEmbedding.trans A.inside))
      ((Fin.castLEEmb (sizes z hz).2).trans (p.2.toEmbedding.trans A.outside))
      A.K A.g A.M A.L test z) (Classical.propDecidable _) 1 0 else 0
  let H (z : ℤ) := frozenPairProbability A.inside A.outside A.K A.g A.M A.L test z
  have hIc : I ∈ slice m (2*A.K) := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hOc : O ∈ slice N (2*A.g) := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hiC (z : ℤ) (hz : z ∈ Z) := position_prefix_frame_distance (2*A.K) (2*(A.K : ℤ)+z).toNat
    (by omega) (sizes z hz).1
  have hoC (z : ℤ) (hz : z ∈ Z) := position_prefix_frame_distance (2*A.g) (2*(A.g : ℤ)-z).toNat
    (by omega) (sizes z hz).2
  have ht := actual_clipped_test_shift_in_parts (K := A.K) (g := A.g) (M := A.M) (L := A.L)
    A.inside A.outside (univ.map A.inside) (univ.map A.outside) hσ hτ subset_rfl subset_rfl hd hsep A.family hF
  let e (z : ℤ) := W z*(5*(A.M : ℝ)*u)
  let d (z : ℤ) := 2*W z*(4*(A.M : ℝ))*u
  have hFbinary (z : ℤ) (hz : z ∈ Z) (p : OrderPair m N) : F z p = 0 ∨ F z p = 1 := by
    simp only [F,dite_eq_left hz]
    split <;> simp
  have hH (z : ℤ) (hz : z ∈ Z) (p : OrderPair m N) : H z (p.1 • I' z) (p.2 • O' z) ∈ Set.Icc 0 1 :=
    frozen_pair_probability_unit_interval A.inside A.outside test z _ _
  have hmean (z : ℤ) (hz : z ∈ Z) :
      (𝔼 p : OrderPair m N, F z p*(1-2*H z (p.1 • I' z) (p.2 • O' z))) =
        𝔼 p : OrderPair m N, H z (p.1 • I' z) (p.2 • O' z)*(1-2*H z (p.1 • I' z) (p.2 • O' z)) := by
    simp only [F,dite_eq_left hz,I',O',prefix_positions_eq_map (sizes z hz).1,
      prefix_positions_eq_map (sizes z hz).2]
    exact frozen_full_order_pairing A.inside A.outside test z (sizes z hz).1 (sizes z hz).2
      (fun U V => 1-2*H z U V)
  have hdist (z : ℤ) (hz : z ∈ Z) :
      (𝔼 p, |(if z ≤ reservedCutoffSum A p then (1 : ℝ) else 0)-F z p|) ≤ e z := by
    have hzr := mem_Ioc.mp hz
    have hclipz : z ∈ Icc lo hi := mem_Icc.mpr ⟨hzr.1.le,hzr.2⟩
    refine le_trans (le_of_eq (expect_congr rfl fun p (_ : p ∈ (univ : Finset (OrderPair m N))) => ?_))
      (actual_reserved_trial_distance A.inside A.outside (univ.map A.inside) (univ.map A.outside)
        hσ hτ subset_rfl subset_rfl hd hsep A.family hF z hclipz hclip hK hg hk hl
        hm hN hroomI hroomO ρ η hρ hη hδ hε (sizes z hz).1 (sizes z hz).2)
    have ht' := reserved_cutoff_sum_threshold A hd hsep hF hclip (by omega) (by omega) hroomI hroomO p z hzr.1.le
    by_cases h : z ≤ reservedCutoffSum A p
    · simp only [F,dite_eq_left hz,h,test,ht'.mp h,ite_true]
    · simp only [F,dite_eq_left hz,h,test,mt ht'.mpr h,ite_false]
  have hshuffle (z : ℤ) (hz : z ∈ Z) (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin N))
      (θ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N))
      (hθ : ∀ x, (x ∈ α • I' z ↔ x ∈ I' z) → θ x = x)
      (hτ : ∀ x, (x ∈ β • O' z ↔ x ∈ O' z) → τ x = x)
      (hδI : ((α • I' z) \ I' z).card+(I' z \ (α • I' z)).card ≤
        2*(((I' z).card-I.card)+(I.card-(I' z).card)))
      (hδO : ((β • O' z) \ O' z).card+(O' z \ (β • O' z)).card ≤
        2*(((O' z).card-O.card)+(O.card-(O' z).card))) :
      (𝔼 p : OrderPair m N, |F z p-F z (p*(θ,τ))|) ≤ d z := by
    let D := Icc (max (-(A.M : ℤ)) (z-A.L)) (min (A.L : ℤ) (z+A.M))
    have hz' := mem_Ioc.mp hz
    have hIz : (I' z).card = (2*(A.K : ℤ)+z).toNat := orderInterval_card _ (by simpa using (sizes z hz).1)
    have hOz : (O' z).card = (2*(A.g : ℤ)-z).toNat := orderInterval_card _ (by simpa using (sizes z hz).2)
    have hi₁ := (mem_powersetCard.mp hIc).2
    have ho₁ := (mem_powersetCard.mp hOc).2
    have hΔI : ((α • I' z) \ I' z).card+(I' z \ (α • I' z)).card ≤ 4*A.M := by
      rw [hIz,hi₁] at hδI
      omega
    have hΔO : ((β • O' z) \ O' z).card+(O' z \ (β • O' z)).card ≤ 4*A.M := by
      rw [hOz,ho₁] at hδO
      omega
    have hr (b : Bool) (i : ℤ) (h : i ∈ D) :=
      frozen_split_position_sizes (K := A.K) (g := A.g) z i b h hclip (by omega) (by omega) (sizes z hz).1 (sizes z hz).2
    have hf (p : OrderPair m N) :
        F z p = if ∃ i ∈ D,
          (i = -(A.M : ℤ) ∨ test' (p.1 • frozenSplitInsidePositions m A.K z false i)
            (p.2 • frozenSplitOutsidePositions N A.g z false i)) ∧
          (z-i = -(A.M : ℤ) ∨ test' (p.1 • frozenSplitInsidePositions m A.K z true i)
            (p.2 • frozenSplitOutsidePositions N A.g z true i)) then 1 else 0 := by
      have hpass := actual_frozen_full_positions A.inside A.outside
        (univ.map A.inside) (univ.map A.outside) subset_rfl subset_rfl hd hsep A.family hF z
        (mem_Icc.mpr ⟨hz'.1.le,hz'.2⟩) (by omega) (by omega) (sizes z hz).1 (sizes z hz).2 p
      simp only [F,dite_eq_left hz]
      exact if_congr hpass rfl rfl
    have hh := frozen_frame_shuffle_scale D (α • I' z) (I' z) (β • O' z) (O' z) θ τ hθ hτ
      (4*A.M) hΔI hΔO (frozenSplitInsidePositions m A.K z) (frozenSplitOutsidePositions N A.g z)
      (fun b i => (if b then z-i else i) = -(A.M : ℤ)) (A.K-A.M) (A.g-A.M)
      (by omega) (by omega) hm hN ρ η hρ hη
      (fun b i hi => ⟨(hr b i hi).1,(hr b i hi).2.2.1,by
        have h := (show ((frozenSplitInsidePositions m A.K z b i).card : ℝ) ≤ A.K+A.M by
          exact_mod_cast (hr b i hi).2.1)
        push_cast at hδ
        linarith only [hδ,h],by
        have h := (show ((frozenSplitOutsidePositions N A.g z b i).card : ℝ) ≤ A.g+A.M by
          exact_mod_cast (hr b i hi).2.2.2)
        push_cast at hε
        linarith only [hε,h]⟩) test' ht.1 ht.2 (F z) (by simpa only [Bool.false_eq_true,ite_false,ite_true] using hf)
    simpa only [d,W,D,u,Nat.cast_mul,Nat.cast_ofNat] using hh
  have hfinal := private_pair_gain_agreement I O hIc hOc (reservedCutoffSum A) lo hi
    (reserved_cutoff_sum_in_clip A) I' O' (fun z hz => (hiC z hz).1) (fun z hz => (hoC z hz).1)
    F hFbinary H hH hmean e d hdist hshuffle
  have hgain := actual_pair_gain_full_order_sum A sizes I' O'
    (fun z hz => orderInterval_card _ (by simpa using (sizes z hz).1))
    (fun z hz => orderInterval_card _ (by simpa using (sizes z hz).2))
  dsimp only at hgain hfinal
  change A.pairGain = ∑ z ∈ Z, (𝔼 p : OrderPair m N,
    H z (p.1 • I' z) (p.2 • O' z)*(1-H z (p.1 • I' z) (p.2 • O' z))) at hgain
  rw [hgain]
  exact hfinal

end WindowTree
