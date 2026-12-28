module

public import FixedProof.Lemma44Sign
public import FixedProof.PinnedReadout

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

/-- The signed scores `Last.Sc.ysign` in the rounding inequality. -/
noncomputable def signedLabel {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x.val < m then c x else -c x

theorem signedMean_eq_mean {n m : ℕ} (p : Prescription) (c : Fin n → ℝ)
    {G : Finset (Fin n)} (sub : G ⊆ p.side n m) :
    signedMean p G c = mean G (signedLabel m c) := by
  cases p with
  | hole =>
    simp only [signedMean, mean]
    apply congrArg (fun x : ℝ => x / (G.card : ℝ))
    apply sum_congr rfl
    intro x hx
    have hx' : x.val < m := by simpa [Prescription.side, inside] using sub hx
    simp [signedLabel, hx']
  | repeatLabel =>
    simp only [signedMean, mean]
    rw [← neg_div, ← sum_neg_distrib]
    apply congrArg (fun x : ℝ => x / (G.card : ℝ))
    apply sum_congr rfl
    intro x hx
    have hx' : ¬ x.val < m := by simpa [Prescription.side, inside] using sub hx
    simp [signedLabel, hx']

/-- The finite nonlinear readout under each actual prescription gives the
squared-tail quantity in `Last.step_at_of_rounding`. The cutoff mass is
in the units of the finite Lemma 44. -/
theorem rounding_tail_of_prescribed_readout {r n m t u d K L B : ℕ}
    {h η : ℝ} {F : Finset (Finset (Fin n))}
    (cut : Cut r n t u d m K h η F) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    (hP : h * √(m : ℝ) ≤ 1) (hLB : L ≤ B)
    (hB3 : (B : ℝ) ^ 3 ≤ (m : ℝ) ^ 2) (hB1 : (B : ℝ) ≤ m / (32 * r))
    {T : Equiv.Perm (Fin n) → ℤ} (hT : ∀ σ ∈ sides n m, -(B : ℤ) ≤ T σ ∧ T σ ≤ L)
    {loss : ℝ} (mass : -(loss * weight n d m K) ≤ ∑ j ∈ Ioc (-(B : ℤ)) L,
      weight n d m (rank K j) *
        (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0))
    {c c₀ : Fin n → ℝ} (centre : Centred m c)
    {μ A weighted κ δ C err uniformError : ℝ}
    (hμ : 0 < μ) (hκ₀ : 0 ≤ κ) (hκ : κ < 1)
    (A₀ : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (insideScale : (t : ℝ) ≤ A * h * m)
    (outsideScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ))
    (uniform : weighted ≤ uniformError)
    (comparison : ∀ p : Prescription, ∀ G ⊆ p.side n m, μ ≤ (G.card : ℝ) →
      r * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) -
        κ * weighted + (1 - κ) *
          (∑ i ∈ range r, dmean n m t u (pin p m G)
            (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) ≤ C * δ + err)
    (small : C * δ + err + (1 - κ) * (2 * A ^ 2 * h) + κ * uniformError +
      r * sizeAllowance T r m h η loss ≤ (1 - κ) * (1 / 16)) :
    (∑ x ∈ univ.filter (fun x => signedLabel m c₀ x < -(1 / 4)), signedLabel m c₀ x ^ 2) ≤
      4 * μ * A ^ 2 + 4 * normSq (fun x => c x - c₀ x) := by
  have side (p : Prescription) (G : Finset (Fin n)) (sub : G ⊆ p.side n m)
      (large : μ ≤ (G.card : ℝ)) :
      r * avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (T σ / √m)) -
        (1 - κ) * mean G (signedLabel m c) ≤
          C * δ + err + (1 - κ) * (2 * A ^ 2 * h) + κ * uniformError := by
    have nonempty : G.Nonempty := card_pos.mp (by exact_mod_cast hμ.trans_le large)
    rw [← signedMean_eq_mean p c sub]
    exact inequality18_9_of_pinned_readout p s ht rep hrep two sub nonempty centre
      cut.hh.le A₀ bound insideScale outsideScale hκ₀ hκ.le
      (comparison p G sub large) uniform
  have signBound (x : Fin n) : -A ≤ signedLabel m c x := by
    unfold signedLabel
    obtain ⟨lo, hi⟩ := abs_le.mp (bound x)
    split
    · exact lo
    · linarith only [hi]
  have piece := projected_tail_from_lemma44 cut hP hLB hB3 hB1 hT mass
    (inside n m) (signedLabel m c) (signedLabel m c₀) hμ hκ signBound small
    (side .hole) (side .repeatLabel)
  have gap : (∑ x, (signedLabel m c x - signedLabel m c₀ x) ^ 2) =
      normSq (fun x => c x - c₀ x) := by
    unfold normSq
    apply sum_congr rfl
    intro x _
    unfold signedLabel
    split <;> ring
  rwa [gap] at piece

end Last.Signs
