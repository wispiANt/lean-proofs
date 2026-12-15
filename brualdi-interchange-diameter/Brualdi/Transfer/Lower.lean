module

public import Brualdi.Transfer.Eval
public import Brualdi.Transfer.Agree
public import Brualdi.Diameter

@[expose] public section
namespace BipartiteFeedback

open Finset

private lemma disjoint_agree {n d : ℕ} (u v : Fin n → Bool)
    (hu : ∑ i, (u i).toNat = d) (hv : ∑ i, (v i).toNat = d)
    (h : ∀ i, u i = true → v i ≠ true) :
    (univ.filter fun i => u i = v i).card = n - 2*d := by
  have hcount (i : Fin n) :
      (if u i = v i then 1 else 0) + (u i).toNat + (v i).toNat = 1 := by
    have hi := h i
    cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv'] at hi ⊢
  have hs := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => hcount i)
  rw [sum_add_distrib, sum_add_distrib, hu, hv, sum_boole] at hs
  simp only [Nat.cast_id, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  omega

/-- Circulant boards with fixed agreement counts require at least d(n-d) switches. -/
theorem circulant_lower_bound (n d : ℕ) (hn : 0 < n) (hd : 2*d ≤ n) :
    ∃ A B : Board n n, SameMargins A B ∧
      (∀ x, colAgree A B x = n - 2*d) ∧
      (∀ i, rowAgree A B i = n - 2*d) ∧
      (∃ k, SwitchPath A B k) ∧
      (∀ k, SwitchPath A B k → d*(n-d) ≤ k) := by
  obtain ⟨hr, hc⟩ := circ_margins hd
  have hm : SameMargins (circA n d) (circB n d) :=
    ⟨fun i => (hr i).1.trans (hr i).2.symm, fun x => (hc x).1.trans (hc x).2.symm⟩
  have hdis (i x : Fin n) : circA n d i x = true → circB n d i x ≠ true := by
    intro ha hb
    simp only [circA, circB, decide_eq_true_eq] at ha hb
    split_ifs at ha hb <;> omega
  refine ⟨circA n d, circB n d, hm, ?_, ?_, ?_, ?_⟩
  · intro x
    exact disjoint_agree (fun i => circA n d i x) (fun i => circB n d i x)
      (hc x).1 (hc x).2 (fun i => hdis i x)
  · intro i
    exact disjoint_agree (circA n d i) (circB n d i) (hr i).1 (hr i).2 (hdis i)
  · obtain ⟨k, hk, _⟩ := interchange_bound hn hn _ _ hm
    exact ⟨k, hk⟩
  · intro k hk
    exact Nat.le_of_add_le_add_left ((circ_gain hd).trans_le (below_path hk))

end BipartiteFeedback
