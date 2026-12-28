module

public import Joined.Tree.FrozenFramePairing
public import Joined.Tree.PrivateFrozenRankComparison

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 600000 in
/-- The two positional private cutoffs and the frozen trial use
the same bottom conventions. At a fixed total offset their
threshold disagreement has the sum of the actual rank errors. -/
theorem actual_reserved_frozen_threshold {m N K g M L : ℕ} (z : ℤ)
    (hclip : L ≤ M) (hK : 8*M ≤ K) (hg : 8*M ≤ g) (hk : 0 < K) (hl : 0 < g)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hroomI : 2*K+4*M ≤ m) (hroomO : 2*g+4*M ≤ N)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hδ : ρ*m ≤ (m : ℝ)-(K+M : ℕ)) (hε : η*N ≤ (N : ℝ)-(g+M : ℕ))
    (test : Row m → Row N → Prop)
    (hshift₁ : ∀ X Y, ∀ x ∈ X, ∀ y ∉ X, x < y → test X Y → test (rightShift X x y) Y)
    (hshift₂ : ∀ X Y, ∀ x ∈ Y, ∀ y ∉ Y, x < y → test X Y → test X (rightShift Y x y)) :
    let R := Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M))
    let P (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) := i = -(M : ℤ) ∨
      test (p.1 • privatePositionBlock m 0 (2*K) K ((K : ℤ)+i).toNat)
        (p.2 • privatePositionBlock N 0 (2*g) g ((g : ℤ)-i).toNat)
    let Q (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) := z-i = -(M : ℤ) ∨
      test (p.1 • privateSuffixPositionBlock m (2*K) (2*K+M) K ((K : ℤ)+(z-i)).toNat)
        (p.2 • privateSuffixPositionBlock N (2*g) (2*g+M) g ((g : ℤ)-(z-i)).toNat)
    let H (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) := i = -(M : ℤ) ∨
      test (orderInterval p.1.toEmbedding 0 ((K : ℤ)+i).toNat)
        (orderInterval p.2.toEmbedding 0 ((g : ℤ)-i).toNat)
    let J (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) := z-i = -(M : ℤ) ∨
      test (orderInterval p.1.toEmbedding ((K : ℤ)+i).toNat ((K : ℤ)+(z-i)).toNat)
        (orderInterval p.2.toEmbedding ((g : ℤ)-i).toNat ((g : ℤ)-(z-i)).toNat)
    (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |(@ite ℝ (∃ i ∈ R, P p i ∧ Q p i) (Classical.propDecidable _) 1 0)-
      (@ite ℝ (∃ i ∈ R, H p i ∧ J p i) (Classical.propDecidable _) 1 0)|) ≤
        (R.card : ℝ)*(5*(M : ℝ) * (2*Real.sqrt 2/(ρ*Real.sqrt (K-M : ℕ)) +
          2*Real.sqrt 2/(η*Real.sqrt (g-M : ℕ)))) := by
  intro R P Q H J
  let f (X : Row m) (Y : Row N) := if test X Y then (1 : ℝ) else 0
  have hf (X : Row m) (Y : Row N) : |f X Y| ≤ 1 := by dsimp [f]; split <;> norm_num
  have hleft (X : Row m) (Y : Row N) (a : Fin m) (ha : a ∈ X) (b : Fin m)
      (hb : b ∉ X) (hab : a < b) : f X Y ≤ f (rightShift X a b) Y := by
    by_cases h : test X Y
    · simp [f,h,hshift₁ X Y a ha b hb hab h]
    · simp [f,h]; split <;> norm_num
  have hright (X : Row m) (Y : Row N) (a : Fin N) (ha : a ∈ Y) (b : Fin N)
      (hb : b ∉ Y) (hab : a < b) : f X Y ≤ f X (rightShift Y a b) := by
    by_cases h : test X Y
    · simp [f,h,hshift₂ X Y a ha b hb hab h]
    · simp [f,h]; split <;> norm_num
  let e := 5*(M : ℝ) * (2*Real.sqrt 2/(ρ*Real.sqrt (K-M : ℕ)) +
      2*Real.sqrt 2/(η*Real.sqrt (g-M : ℕ)))
  let r (i : ℤ) (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
    |(@ite ℝ (P p i) (Classical.propDecidable _) 1 0)-(@ite ℝ (H p i) (Classical.propDecidable _) 1 0)|+
      |(@ite ℝ (Q p i) (Classical.propDecidable _) 1 0)-(@ite ℝ (J p i) (Classical.propDecidable _) 1 0)|
  have hs : (∑ _ ∈ R, e) = (R.card : ℝ)*e := by rw [sum_const,nsmul_eq_mul]
  let S : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) := univ
  have hdist := split_threshold_distance_with_decisions S R P Q H J
    (fun p => Classical.propDecidable _) (fun p => Classical.propDecidable _)
  change _ ≤ ∑ i ∈ R, (𝔼 p ∈ S, r i p) at hdist
  have hb : ∀ i ∈ R, (𝔼 p ∈ S, r i p) ≤ e := by
    intro i hi
    obtain ⟨his,hif⟩ := mem_Icc.mp hi
    have hil := le_trans (le_max_left (-(M : ℤ)) (z-L)) his
    have hiu := le_trans hif (min_le_left (L : ℤ) (z+M))
    have hjl := le_trans hif (min_le_right (L : ℤ) (z+M))
    have hju := le_trans (le_max_right (-(M : ℤ)) (z-L)) his
    have hb₁ : i ∈ Icc (-(M : ℤ)) (L : ℤ) := mem_Icc.mpr ⟨hil,hiu⟩
    have hb₂ : z-i ∈ Icc (-(M : ℤ)) (L : ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
    have hpair := private_frozen_position_pair (m := m) (N := N) z i hb₁ hb₂
      hclip hK hg hk hl hm hN hroomI hroomO ρ η hρ hη hδ hε f (fun _ _ X _ Y _ => hf X Y)
      (fun _ _ X _ Y _ => hleft X Y) (fun _ _ X _ Y _ => hright X Y)
    dsimp only at hpair
    dsimp only [r]
    refine (expect_le_expect fun p (_ : p ∈ (univ : Finset (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))) => add_le_add ?_ ?_).trans hpair
    · by_cases he : i = -(M : ℤ)
      · simp only [P,H,he,true_or,ite_true,sub_self,abs_zero]; exact abs_nonneg _
      · simp only [P,H,he,false_or,f,le_refl]
    · by_cases he : z-i = -(M : ℤ)
      · simp only [Q,J,he,true_or,ite_true,sub_self,abs_zero]; exact abs_nonneg _
      · simp only [Q,J,he,false_or,f,le_refl]
  calc
    _ ≤ ∑ i ∈ R, (𝔼 p ∈ S, r i p) := hdist
    _ ≤ ∑ _ ∈ R, e := sum_le_sum hb
    _ = _ := hs

end WindowTree
