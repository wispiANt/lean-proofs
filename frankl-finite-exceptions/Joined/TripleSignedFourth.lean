module

public import Joined.TripleRandomPairDrift

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_signed_fourth {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L P η : ℝ) (hL : 0 ≤ L) (hP : 1 ≤ P) (hη : 0 < η)
    (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ) (z i l h : ℤ) (hi : i ∈ Icc l h)
    (hX : (η*P)^2 ≤ (((A.card : ℤ)+i).toNat : ℝ))
    (hV : (η*P)^2 ≤ (((D.card : ℤ)-(z-i)).toNat : ℝ)) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let M := N*(1+2*(((u.1-v.1)/2)^2*(p₁:ℝ)+((u.2-v.2)/2)^2*(p₂:ℝ)))
    let F := tripleProductWeight p₁ p₂ N u v
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    TrialReadFits A B l h s t →
    (𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      tripleSignedDrift A C B D c d P F z i p o ^ 4) ≤ R/P^8 := by
  intro s t M F Q R hfit
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfit
  obtain ⟨hil,hih⟩ := mem_Icc.mp hi
  let a := (A.card : ℤ)+i
  let b := (C.card : ℤ)+(z-i)
  let k := (B.card : ℤ)-i
  let m := (D.card : ℤ)-(z-i)
  have hs : a+b = s := by unfold a b s; ring
  have ht : k+m = t := by unfold k m t; ring
  have ha : 0 ≤ a := by unfold a; omega
  have hk : 0 ≤ k := by unfold k; omega
  have hb : 0 ≤ b := by unfold a at hs; omega
  have hm : 0 ≤ m := by unfold k at ht; omega
  obtain ⟨hX',_,hxy,_⟩ := trial_front_back α s a b ha (by omega) hb (by omega) h₃
  obtain ⟨_,hV',huv,_⟩ := trial_front_back β t k m hk (by omega) hm (by omega) h₆
  let X := trialFront α a
  let Y := trialBack α s b
  let U := trialFront β k
  let V := trialBack β t m
  have he : X.card = a.toNat := by unfold X; omega
  have he' : V.card = m.toNat := by unfold V; omega
  have hmain := triple_random_pair_drift X Y U V (hxy hs.le) (huv ht.le)
    c d hc hd L P η hL hP hη hbc hbd (by rw [he]; exact hX) (by rw [he']; exact hV) p₁ p₂ N hN u v
  rw [expect_comm]
  refine le_trans (expect_le_expect fun o _ => ?_) (expect_const (trial_order_preserves s t).1 _).le
  refine le_trans ?_ hmain
  apply le_of_eq
  refine Fintype.expect_equiv (Equiv.mulRight o) _ _ fun p => ?_
  unfold tripleSignedDrift
  split_ifs <;> simp only [neg_one_mul,one_mul,(show Even (4 : ℕ) from ⟨2,rfl⟩).neg_pow] <;> rfl

end Window.Pairs
