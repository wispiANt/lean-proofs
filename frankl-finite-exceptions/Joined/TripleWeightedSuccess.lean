module

public import Joined.TripleMarginReads
public import Joined.TripleParentWeightedError
public import Joined.TripleStoppedNormalizer

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_weighted_success (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (X Y : ℤ → TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η R E : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hR : 1 ≤ R) (hE : 0 ≤ E)
    (ε H : ℝ) (hε : 0 ≤ ε) (hH : 0 ≤ H) (n₁ n₂ : ℕ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (parent : ℤ → TrialOrders α β → ℝ) (truth : ℤ → TrialOrders α β → Bool) :
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let Z := Icc (l+l) (h+h)
    let O (z : ℤ) := trialOrdersAt α β (s z) (t z)
    let W := tripleProductWeight p₁ p₂ N u v
    let split := tripleSplitWeight A C B D c d P W
    let m := N*(1+2*(((u.1-v.1)/2)^2*(p₁:ℝ)+((u.2-v.2)/2)^2*(p₂:ℝ)))
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let J := 8 * (m * (4*L)^2)^4 + 128 * (m*2)^4 * Q / η^4
    let e (z : ℤ) := P/P^2 + (ε+(1+z.natAbs)/P^2)*P/P
    (∀ z ∈ Z, TrialReads A B true l h (s z) (t z) f (X z)) →
    (∀ z ∈ Z, 2^16 * (𝔼 p : TrialOrders α β, 𝔼 o ∈ O z,
      (((X z (p*o)).natAbs:ℝ)^16 + ((Y z (p*o)).natAbs:ℝ)^16)) ≤ R^4*P^16) →
    (∀ z ∈ Z, ∀ p, 0 ≤ parent z p ∧ parent z p ≤ H) →
    (∀ z ∈ Z, ∀ p, ∀ o ∈ O z, z ≤ X z (p*o) + Y z (p*o) → truth z p = true) →
    (∀ z ∈ Z, (𝔼 p : TrialOrders α β, ((𝔼 o ∈ O z, split z p o 0) - 1)^2) ≤ (E*e z)^2) →
    (∑ z ∈ Z, 𝔼 p : TrialOrders α β, 𝔼 o ∈ O z,
      parent z p * split z p o (X z (p*o)) * cutoffDifference (X z (p*o)+Y z (p*o)) z) -
      H*(128*R*(max 1 N)*(E+64*R*(1+J))*(P^2/P^2+ε*P^2/P+P^3/(P^2*P))) ≤
    ∑ z ∈ Z, 𝔼 p, parent z p * ((if truth z p then 1 else 0) - baseline z) := by
  intro s t Z O W split m Q J e hX hm hp ht hcenter
  have hP' : 0 < P := by linarith
  have hJ : 0 ≤ J := by unfold J Q; positivity
  obtain ⟨_,fit⟩ := triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb
  let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (R*P^4/(i.natAbs : ℝ)^4)
  let mass (z : ℤ) (p o : TrialOrders α β) := split z p o (X z (p*o))
  let pass (z : ℤ) (p o : TrialOrders α β) := decide (z ≤ X z (p*o)+Y z (p*o))
  obtain ⟨hq,hM,hprof⟩ := trial_split_profile (Γ := TrialOrders α β) (Ω := TrialOrders α β) P R hP hR
  have ho (z : ℤ) : (O z).Nonempty := (trial_order_preserves _ _).1
  have htail (z) (hz : z ∈ Z) := hprof univ (fun _ => O z) (fun p o => X z (p*o))
    (fun p o => Y z (p*o)) univ_nonempty (fun _ _ => ho z) (hm z hz)
  have he (z) : P/P^2 ≤ e z := by unfold e; exact le_add_of_nonneg_right (by positivity)
  have he' (z) : 0 ≤ e z := (show 0 ≤ P/P^2 by positivity).trans (he z)
  have hmass (z) (_ : z ∈ Z) (p : TrialOrders α β) (_ : p ∈ univ) (o) (_ : o ∈ O z) :
      0 ≤ mass z p o ∧ mass z p o ≤ max 1 N := by
    dsimp only [mass,split,tripleSplitWeight,W,tripleProductWeight]
    refine ⟨by positivity,le_trans ?_ (le_max_right _ _)⟩
    apply mul_le_of_le_one_right hN
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hn (z) (hz : z ∈ Z) :
      (𝔼 p, (trialNormalizer (O z) (mass z p) - 1)^2) ≤ ((E+64*R*(1+J))*e z)^2 := by
    have hez := he' z
    refine (triple_stopped_normalizer p₁ p₂ N hN u v A C B D l h hl hh f (X z) c d hc hd
      L hL hbc hbd P η R (E*e z) hP hη hR (by positivity) z (fit z hz).1 (hX z hz) (fit z hz).2.2
      (fun i => htail z hz i _ (by simp)) (hcenter z hz)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul,mul_div_assoc]
    gcongr
    exact he z
  have hr := triple_parent_weighted_error Z (fun _ => univ) (fun z _ => O z) mass pass truth parent
    P R (E+64*R*(1+J)) (max 1 N) H ε hε q hP hR (by positivity) (le_max_left _ _) hH
    (fun i _ => hq i) (fun i _ => hM i) (fun z _ _ _ => ho z) hmass (fun z hz p _ => hp z hz p)
    (fun z hz p _ o ho hpass => ht z hz p o ho (of_decide_eq_true hpass)) hn
    (by
      intro z hz
      simpa only [pass,decide_eq_true_eq,cutoffDifference] using!
        htail z hz z (fun p o => X z (p*o)+Y z (p*o)) (by simp))
  simpa only [pass,mass,decide_eq_true_eq,cutoffDifference] using! hr

end Window.Pairs
