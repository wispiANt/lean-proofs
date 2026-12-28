module

public import FixedProof.PrefixSecondMoment
public import FixedProof.Scores.Bridge

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 800000 in
/-- The prefix maximum bound on a finite side, with an arbitrary fixed
permutation of the read positions. A cyclic permutation reads a segment
and reversal reads it backwards. -/
theorem order_prefix_max_sq {α : Type*} [DecidableEq α]
    {I : Finset α} {c : α → ℝ} (hc : ∑ x ∈ I, c x = 0)
    (ρ : Equiv.Perm (Fin I.card)) {q : ℝ} (hq : 0 < q) {i : ℕ}
    (hi : (i : ℝ) ≤ (1 - q) * I.card) (hI : 1 < I.card) :
    (𝔼 w : Od I, runMax (fun j (z : Od I) =>
      |∑ x ∈ Od.im (ρ.trans z) (iv I.card 0 j), c x|) i w ^ (2 : ℕ)) ≤
      (2 / q) ^ 2 * ((i : ℝ) / I.card * ∑ x ∈ I, c x ^ 2) := by
  let equiv : Od I ≃ LastTools.Ord I :=
    (Equiv.equivCongr ρ.symm (Equiv.refl I)).trans
      ((Equiv.symmEquiv (Fin I.card) I).trans
        (Equiv.equivCongr (Equiv.refl I) (finCongr (Fintype.card_coe I).symm)))
  have ec (z : Od I) (j : ℕ) :
      (∑ x ∈ Od.im (ρ.trans z) (iv I.card 0 j), c x) =
        ∑ x ∈ pre (equiv z) j, c x.val := by
    unfold Od.im
    rw [sum_image (fun _ _ _ _ hab => Od.inj (ρ.trans z) hab)]
    refine sum_bij (fun a _ => (ρ.trans z) a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rw [mem_pre]
      have hj := (mem_iv.mp ha).2
      simpa [equiv, Equiv.equivCongr, Equiv.symm_trans_apply] using hj
    · intro a _ b _ hab
      exact (ρ.trans z).injective hab
    · intro x hx
      refine ⟨(ρ.trans z).symm x, ?_, by simp⟩
      rw [mem_iv]
      refine ⟨by positivity, ?_⟩
      rw [mem_pre] at hx
      simpa [equiv, Equiv.equivCongr, Equiv.symm_trans_apply] using hx
  let old : Fintype (Od I) := inferInstance
  let lhs := 𝔼 w : Od I, runMax (fun j (z : Od I) => |∑ x ∈ Od.im (ρ.trans z) (iv I.card 0 j), c x|) i w ^ (2 : ℕ)
  change lhs ≤ _
  letI : DecidableEq I := Classical.decEq I
  letI : Fintype (Od I) := old
  have center : ∑ x : I, c x.val = 0 := by
    rw [← attach_eq_univ, sum_attach]
    exact hc
  have A := expect_max_prefix_sq center hq
    (by simpa only [Fintype.card_coe] using hi) (by simpa only [Fintype.card_coe] using hI)
  have law : lhs =
      𝔼 e : LastTools.Ord I, runMax (fun j (z : LastTools.Ord I) => |∑ x ∈ pre z j, c x.val|) i e ^ (2 : ℕ) := by
    unfold lhs
    refine Fintype.expect_equiv equiv _ _ ?_
    intro z
    let f (j : ℕ) (w : Od I) := |∑ x ∈ Od.im (ρ.trans w) (iv I.card 0 j), c x|
    let g (j : ℕ) (w : LastTools.Ord I) := |∑ x ∈ pre w j, c x.val|
    change runMax f i z ^ 2 = runMax g i (equiv z) ^ 2
    apply congrArg (fun x : ℝ => x ^ 2)
    apply le_antisymm
    · exact runMax_le (fun j hj => (congrArg abs (ec z j)).le.trans (le_runMax g hj (equiv z)))
    · exact runMax_le (fun j hj => (congrArg abs (ec z j)).symm.le.trans (le_runMax f hj z))
  rw [law]
  have hs : (∑ x : I, c x.val ^ 2) = ∑ x ∈ I, c x ^ 2 := by
    exact (show ∑ x ∈ (univ : Finset I), c x.val ^ 2 = _ from by
      exact (congrArg (fun b : Finset I => ∑ x ∈ b, c x.val ^ 2) (show I.attach = (univ : Finset I) from Finset.attach_eq_univ)).symm.trans
        (Finset.sum_attach I (fun x => c x ^ 2)))
  refine A.trans_eq ?_
  change (2 / q) ^ 2 * ((i : ℝ) / Fintype.card I * ∑ x : I, c x.val ^ 2) = _
  have e : (Fintype.card I : ℝ) = (I.card : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_coe I)
  exact congrArg₂ (fun (a b : ℝ) => (2 / q) ^ 2 * ((i : ℝ) / a * b)) e hs

end Last
