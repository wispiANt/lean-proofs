module

public import Joined.Tree.ActualFrozenPositionTest
public import Joined.Tree.RepartitionFreshOrder
public import Joined.Tree.ReservedCutoffSum

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- An independent completion of an exact ordered central block is a
uniform order with the same assignments on that block. -/
theorem private_order_completion {m : ℕ} (C : Row m) (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → ℝ) :
    (𝔼 ρ ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ∀ x ∈ C, ρ x = x), f (π*ρ)) =
      𝔼 q ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun q => ∀ x ∈ C, q x = π x), f q := by
  refine expect_nbij (fun ρ => π*ρ) ?_ (fun _ _ => rfl) (fun _ _ _ _ h => mul_left_cancel h) ?_
  · intro ρ hρ
    exact mem_filter.mpr ⟨mem_univ _,fun x hx => congrArg π ((mem_filter.mp hρ).2 x hx)⟩
  · intro q hq
    refine ⟨π⁻¹*q,mem_filter.mpr ⟨mem_univ _,?_⟩,mul_inv_cancel_left _ _⟩
    intro x hx
    change π.symm (q x) = x
    rw [(mem_filter.mp hq).2 x hx,π.symm_apply_apply]

/-- Changing an unread order can displace at most the number of
queried positions outside the revealed central block. -/
theorem private_read_displacement {m : ℕ} (C X : Row m) (ρ : Equiv.Perm (Fin m))
    (hρ : ∀ x ∈ C, ρ x = x) : (X \ ρ • X).card ≤ (X \ C).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨hX,hx'⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hX,fun hC => hx' ?_⟩
  rw [← image_smul]
  exact mem_image.mpr ⟨x,hX,hρ x hC⟩

/-- A shuffle of a central set preserves all but its unread or fresh
positions in a fixed-rank test. -/
theorem private_setwise_read_displacement {m : ℕ} (C X : Row m) (ρ : Equiv.Perm (Fin m))
    (hρ : ρ • C = C) : (X \ ρ • X).card ≤ (X \ C).card+(C \ X).card := by
  have hs : X \ ρ • X ⊆ (X \ C) ∪ ρ • (C \ X) := by
    intro x hx
    obtain ⟨hX,hx'⟩ := mem_sdiff.mp hx
    by_cases hC : x ∈ C
    · refine mem_union_right _ ?_
      rw [← image_smul]
      have hy : x ∈ ρ • C := hρ.symm ▸ hC
      rw [← image_smul] at hy
      obtain ⟨y,hy,hyx⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => hx' (by
        rw [← image_smul]
        exact mem_image.mpr ⟨y,h,hyx⟩)⟩,hyx⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hX,hC⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans_eq ?_)
  rw [Finset.card_smul_finset]

/-- Equality of all clip tests implies equality of the last passing
offset. The sum of their mismatch indicators controls disagreement. -/
theorem last_passing_mismatch (lo hi : ℤ) (F G : ℤ → Prop) :
    (if lastPassing lo hi F ≠ lastPassing lo hi G then (1 : ℝ) else 0) ≤
      ∑ z ∈ Ioc lo hi, |(if F z then (1 : ℝ) else 0)-(if G z then (1 : ℝ) else 0)| := by
  by_cases H : ∃ z ∈ Ioc lo hi, ¬ (F z ↔ G z)
  · obtain ⟨z,hz,hneq⟩ := H
    have hsum := single_le_sum (f := fun j : ℤ => |(if F j then (1 : ℝ) else 0)-(if G j then (1 : ℝ) else 0)|)
      (fun j _ => abs_nonneg _) hz
    have he : |(if F z then (1 : ℝ) else 0)-(if G z then (1 : ℝ) else 0)| = 1 := by
      by_cases hf : F z <;> by_cases hg : G z <;> simp_all
    rw [he] at hsum
    exact (by split <;> norm_num : (if lastPassing lo hi F ≠ lastPassing lo hi G then (1 : ℝ) else 0) ≤ 1).trans hsum
  · have he : (Ioc lo hi).filter F = (Ioc lo hi).filter G := by
      ext z
      simp only [mem_filter]
      exact and_congr_right fun hz => not_not.mp (fun hn => H ⟨z,hz,hn⟩)
    have hc : lastPassing lo hi F = lastPassing lo hi G := by
      simp only [lastPassing,he]
    simp only [hc,ne_eq,not_true_eq_false,ite_false]
    exact sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 650000 in
/-- A last-passing cutoff has small disagreement when the unread
positions are independently reshuffled. The estimate holds for every
fixed reshuffle of positions, which permits independent averaging. -/
theorem private_reshuffle_cutoff_bound {m N : ℕ}
    (K g M L : ℕ) (X : ℤ → Row m) (Y : ℤ → Row N)
    (C : Row m) (D : Row N) (ρ : OrderPair m N)
    (hρ : ρ.1 • C = C) (hθ : ρ.2 • D = D)
    (hclip : L ≤ M) (hK : M < K) (hg : M < g)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hm' : K+M ≤ m) (hN' : g+M ≤ N)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hδ : c*m ≤ (m : ℝ)-(K+M : ℕ)) (hε : d*N ≤ (N : ℝ)-(g+M : ℕ))
    (hX : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), (X z).card = ((K : ℤ)+z).toNat ∧ (X z \ C).card+(C \ X z).card ≤ M)
    (hY : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), (Y z).card = ((g : ℤ)-z).toNat ∧ (Y z \ D).card+(D \ Y z).card ≤ M)
    (test : Row m → Row N → Prop)
    (hleft : ∀ U V, ∀ x ∈ U, ∀ y ∉ U, x < y → test U V → test (rightShift U x y) V)
    (hright : ∀ U V, ∀ x ∈ V, ∀ y ∉ V, x < y → test U V → test U (rightShift V x y)) :
    let T (p : OrderPair m N) := lastPassing (-(M : ℤ)) L (fun z => test (p.1 • X z) (p.2 • Y z))
    (𝔼 p : OrderPair m N, if T p ≠ T (p*ρ) then (1 : ℝ) else 0) ≤
      2*(M : ℝ)^2*(2*Real.sqrt 2/(c*Real.sqrt (K-M : ℕ))+2*Real.sqrt 2/(d*Real.sqrt (g-M : ℕ))) := by
  intro T
  let S := Ioc (-(M : ℤ)) (L : ℤ)
  let f (U : Row m) (V : Row N) := if test U V then (1 : ℝ) else 0
  let F (z : ℤ) (p : OrderPair m N) := |f (p.1 • X z) (p.2 • Y z)-f ((p*ρ).1 • X z) ((p*ρ).2 • Y z)|
  let e := (M : ℝ)*(2*Real.sqrt 2/(c*Real.sqrt (K-M : ℕ))+2*Real.sqrt 2/(d*Real.sqrt (g-M : ℕ)))
  have he : 0 ≤ e := by dsimp only [e]; positivity
  refine (expect_le_expect (fun p _ => last_passing_mismatch (-(M : ℤ)) L
    (fun z => test (p.1 • X z) (p.2 • Y z)) (fun z => test ((p*ρ).1 • X z) ((p*ρ).2 • Y z)))).trans ?_
  change (𝔼 p : OrderPair m N, ∑ z ∈ S, F z p) ≤ _
  rw [expect_sum_comm]
  have hrank (z : ℤ) (hz : z ∈ S) : (𝔼 p : OrderPair m N, F z p) ≤ e := by
    let k := ((K : ℤ)+z).toNat
    let l := ((g : ℤ)-z).toNat
    obtain ⟨hx,hxc⟩ := hX z hz
    obtain ⟨hy,hyc⟩ := hY z hz
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    have hk : K-M ≤ k := by dsimp only [k]; omega
    have hl : g-M ≤ l := by dsimp only [l]; omega
    have hk' : k ≤ K+M := by dsimp only [k]; omega
    have hl' : l ≤ g+M := by dsimp only [l]; omega
    have hcard {n a : ℕ} (U : Row n) (hU : U.card = a) (π : Equiv.Perm (Fin n)) :
        π • U ∈ slice n a :=
      mem_powersetCard.mpr ⟨subset_univ _,(Finset.card_smul_finset π U).trans hU⟩
    have hbi (U : Row m) (V : Row N) : |f U V| ≤ 1 := by dsimp only [f]; split <;> norm_num
    have hli (U : Row m) (V : Row N) (x : Fin m) (hx : x ∈ U) (y : Fin m) (hy : y ∉ U) (hxy : x < y) :
        f U V ≤ f (rightShift U x y) V := by
      dsimp only [f]
      by_cases hp : test U V
      · simp only [hp,hleft U V x hx y hy hxy hp,ite_true,le_refl]
      · simp only [hp,ite_false]; split <;> norm_num
    have hri (U : Row m) (V : Row N) (x : Fin N) (hx : x ∈ V) (y : Fin N) (hy : y ∉ V) (hxy : x < y) :
        f U V ≤ f U (rightShift V x y) := by
      dsimp only [f]
      by_cases hp : test U V
      · simp only [hp,hright U V x hx y hy hxy hp,ite_true,le_refl]
      · simp only [hp,ite_false]; split <;> norm_num
    have hδ' : c*m ≤ (m : ℝ)-k := by
      have hh : (k : ℝ) ≤ (K : ℝ)+M := by exact_mod_cast hk'
      push_cast at hδ
      linarith only [hh,hδ]
    have hε' : d*N ≤ (N : ℝ)-l := by
      have hh : (l : ℝ) ≤ (g : ℝ)+M := by exact_mod_cast hl'
      push_cast at hε
      linarith only [hh,hε]
    have ht := permuted_product_positions_coupling (X z) (ρ.1 • X z) (Y z) (ρ.2 • Y z)
      (mem_powersetCard.mpr ⟨subset_univ _,hx⟩) (hcard _ hx _) (mem_powersetCard.mpr ⟨subset_univ _,hy⟩) (hcard _ hy _)
      hm hN (by omega : 0 < k) (by omega : 0 < l) (hk'.trans hm') (hl'.trans hN')
      c d hc hd hδ' hε' f (fun U _ V _ => hbi U V)
      (fun U _ V _ => hli U V) (fun U _ V _ => hri U V)
    have hF : (𝔼 p : OrderPair m N, F z p) ≤
        ((X z \ ρ.1 • X z).card : ℝ)*(2*Real.sqrt 2/(c*Real.sqrt k))+
          ((Y z \ ρ.2 • Y z).card : ℝ)*(2*Real.sqrt 2/(d*Real.sqrt l)) := by
      simpa only [F,Prod.fst_mul,Prod.snd_mul,mul_smul] using ht
    have hxM : (X z \ ρ.1 • X z).card ≤ M := (private_setwise_read_displacement C (X z) ρ.1 hρ).trans hxc
    have hyM : (Y z \ ρ.2 • Y z).card ≤ M := (private_setwise_read_displacement D (Y z) ρ.2 hθ).trans hyc
    have hbound (a b card : ℕ) (x : ℝ) (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (hcard : card ≤ M) :
        (card : ℝ)*(2*Real.sqrt 2/(x*Real.sqrt b)) ≤ (M : ℝ)*(2*Real.sqrt 2/(x*Real.sqrt a)) := by
      have ht := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (a : ℝ) ≤ b by exact_mod_cast hab)) hx.le
      have hs : 0 < x*Real.sqrt a := mul_pos hx (Real.sqrt_pos.mpr (by exact_mod_cast ha))
      exact mul_le_mul (by exact_mod_cast hcard) (div_le_div_of_nonneg_left (by positivity) hs ht)
        (by positivity) (by positivity)
    exact hF.trans (by
      dsimp only [e]
      rw [mul_add]
      exact add_le_add (hbound _ _ _ _ (by omega) hk hc hxM) (hbound _ _ _ _ (by omega) hl hd hyM))
  have hS : S.card ≤ 2*M := by dsimp only [S]; rw [Int.card_Ioc]; omega
  calc
    _ ≤ ∑ _ ∈ S, e := sum_le_sum hrank
    _ = (S.card : ℝ)*e := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(M : ℝ))*e := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) he
    _ = _ := by dsimp only [e]; ring

end WindowTree
