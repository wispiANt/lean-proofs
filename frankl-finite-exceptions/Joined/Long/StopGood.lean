module

public import Joined.HiddenConditionalFeasible
public import Joined.Long.FieldNorms

@[expose] public section

/-! The conditions of `LocalFields.Good` for the fields of the first stop (§33.5): the count,
the norms, the bounds of the tests, the modes, the sizes and the room of each field. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

variable {a : Parameters} (b : Split a)

theorem trial_probability_mem {M : ℕ} {L : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (u : Fin f.count) (c : Fin a.n → ℝ) (P : ℝ) {h : ℝ → ℝ} (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2)
    (test : ℤ → Row a.n → Prop) (z : ℤ) (A : Row a.n) :
    trialProbability b f u hm c P h test z A ∈ Set.Icc (0:ℝ) 1 := by
  rcases (univ.filter fun o : ChainOrders b => aggregateRow b hm o z = A).eq_empty_or_nonempty
    with h0 | h0
  · simp [trialProbability, splitProbability, h0]
  · exact split_probability_mem _ h0 _ _ fun _ _ => (hh _).1

/-- Room of the fields of the first stop. -/
structure StopFieldRoom (N : ℕ) (κ R : ℝ) : Prop where
  R_nonneg : 0 ≤ R
  inner : (N : ℝ) + R + κ * b.K ≤ b.K
  outer : (N : ℝ) + R + κ * b.g ≤ b.g
  inside : 2 * (b.K : ℝ) + N + R + κ * b.K ≤ b.m
  outside : 2 * (b.g : ℝ) + N + R + κ * b.g ≤ b.N

theorem stop_fields_room (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P R : ℝ) (χ : ℝ → ℝ) (I : ℤ → ℝ)
    {N : ℕ} (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : StopFieldRoom b N κ R) (j : Fin (stopFields b c P R χ I N p test).count) :
    FieldRoom b ((stopFields b c P R χ I N p test).sup j) κ R ∧
      FieldRoom b ((stopFields b c P R χ I N p test).dis j) κ R := by
  obtain ⟨hR, h1, h2, h3, h4⟩ := h
  have hj : (j : ℕ) < 2 * N + 1 := j.isLt
  have hK0 : (0:ℝ) ≤ κ * b.K := by positivity
  have hg0 : (0:ℝ) ≤ κ * b.g := by positivity
  have hjN : ((j : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (show (j : ℕ) ≤ 2 * N by omega)
  have hNK : N ≤ b.K := by exact_mod_cast (show (N : ℝ) ≤ b.K by linarith)
  have hNg : N ≤ b.g := by exact_mod_cast (show (N : ℝ) ≤ b.g by linarith)
  constructor
  · intro X hX hY
    obtain ⟨x1, x2⟩ := abs_le.mp hX
    obtain ⟨y1, y2⟩ := abs_le.mp hY
    set z : ℤ := (j : ℤ) - N with hz
    have e1 : (((2 * (b.K : ℤ) + z).toNat : ℕ) : ℝ) = 2 * b.K + j - N := by
      rw [show ((2 * (b.K : ℤ) + z).toNat : ℕ) = 2 * b.K + j - N by omega]
      push_cast [show N ≤ 2 * b.K + j by omega]; ring
    have e2 : (((2 * (b.g : ℤ) - z).toNat : ℕ) : ℝ) = 2 * b.g + N - j := by
      rw [show ((2 * (b.g : ℤ) - z).toNat : ℕ) = 2 * b.g + N - j by omega]
      push_cast [show (j : ℕ) ≤ 2 * b.g + N by omega]; ring
    have k1 : κ * (b.K : ℝ) ≤ (((2 * (b.K : ℤ) + z).toNat : ℕ) : ℝ) - prefixCount b.m X := by
      rw [e1]; linarith
    have k2 : κ * (b.g : ℝ) ≤ (((2 * (b.g : ℤ) - z).toNat : ℕ) : ℝ) -
        ((X.card - prefixCount b.m X : ℕ) : ℝ) := by rw [e2]; linarith
    refine ⟨hidden_field_feasible b hm _ X ?_ ?_ ?_ ?_, k1, k2⟩
    · have : (((2 * (b.K : ℤ) + z).toNat : ℕ) : ℝ) ≤ b.m := by rw [e1]; linarith
      exact_mod_cast this
    · have : (((2 * (b.g : ℤ) - z).toNat : ℕ) : ℝ) ≤ b.N := by rw [e2]; linarith
      exact_mod_cast this
    · change prefixCount b.m X ≤ (2 * (b.K : ℤ) + z).toNat
      exact_mod_cast (show (prefixCount b.m X : ℝ) ≤ (((2 * (b.K : ℤ) + z).toNat : ℕ) : ℝ) by
        linarith)
    · change X.card - prefixCount b.m X ≤ (2 * (b.g : ℤ) - z).toNat
      exact_mod_cast (show ((X.card - prefixCount b.m X : ℕ) : ℝ) ≤
        (((2 * (b.g : ℤ) - z).toNat : ℕ) : ℝ) by linarith)
  · intro X hX hY
    obtain ⟨x1, x2⟩ := abs_le.mp hX
    obtain ⟨y1, y2⟩ := abs_le.mp hY
    set l : ℤ := (j : ℤ) - N with hl
    have e1 : ((((b.K : ℤ) + l).toNat : ℕ) : ℝ) = b.K + j - N := by
      rw [show (((b.K : ℤ) + l).toNat : ℕ) = b.K + j - N by omega]
      push_cast [show N ≤ b.K + j by omega]; ring
    have e2 : ((((b.g : ℤ) - l).toNat : ℕ) : ℝ) = b.g + N - j := by
      rw [show (((b.g : ℤ) - l).toNat : ℕ) = b.g + N - j by omega]
      push_cast [show (j : ℕ) ≤ b.g + N by omega]; ring
    have k1 : κ * (b.K : ℝ) ≤ (b.m : ℝ) - prefixCount b.m X - ((((b.K : ℤ) + l).toNat : ℕ) : ℝ) := by
      rw [e1]; linarith
    have k2 : κ * (b.g : ℝ) ≤ (b.N : ℝ) - ((X.card - prefixCount b.m X : ℕ) : ℝ) -
        ((((b.g : ℤ) - l).toNat : ℕ) : ℝ) := by rw [e2]; linarith
    refine ⟨hidden_field_feasible b hm _ X ?_ ?_ ?_ ?_, k1, k2⟩
    · have : ((((b.K : ℤ) + l).toNat : ℕ) : ℝ) ≤ b.m := by rw [e1]; linarith
      exact_mod_cast this
    · have : ((((b.g : ℤ) - l).toNat : ℕ) : ℝ) ≤ b.N := by rw [e2]; linarith
      exact_mod_cast this
    · change prefixCount b.m X + ((b.K : ℤ) + l).toNat ≤ b.m
      exact_mod_cast (show (prefixCount b.m X : ℝ) + ((((b.K : ℤ) + l).toNat : ℕ) : ℝ) ≤ b.m by
        linarith)
    · change X.card - prefixCount b.m X + ((b.g : ℤ) - l).toNat ≤ b.N
      exact_mod_cast (show ((X.card - prefixCount b.m X : ℕ) : ℝ) +
        ((((b.g : ℤ) - l).toNat : ℕ) : ℝ) ≤ b.N by linarith)

/-- **The fields of the first stop are good**, if the two cutoffs have fourth moments at most `E`
with `128 E ≤ t⁴` and the sizes leave room. -/
theorem stop_fields_good {M M' : ℕ} {L L' : ℤ} (hm : b.m ≤ a.n) (f : PrivateRankTests b M L)
    (f' : PrivateRankTests b M' L') (hf' : f'.Valid) (u : Fin f.count) (u' : Fin f'.count)
    {H N : ℕ} (hcut : ∀ o, |f.cutoff o u| ≤ (H : ℤ)) (hroom : TrialRoom b H N) (hM' : N + H ≤ M')
    (hNM : N < M') (c : Fin a.n → ℝ) (P R : ℝ) {h χ : ℝ → ℝ} (hh : ∀ t, h t ∈ Set.Icc (0:ℝ) 2)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) {E t : ℝ} (hE : 𝔼 o, (f.cutoff o u : ℝ)^4 ≤ E)
    (hE' : 𝔼 o, (f'.cutoff o u' : ℝ)^4 ≤ E) (ht : 0 ≤ t) (hEt : 128 * E ≤ t^4)
    {C κ S : ℝ} (hκ : 0 ≤ κ) (hfr : StopFieldRoom b N κ R) (hcount : 2 * (N : ℝ) + 1 ≤ C * R)
    (hnorm : 4 * t + 3 ≤ C * S) :
    let test : ℤ → Row a.n → Prop := fun l X => f'.test u' l X = true
    (stopFields b c P R χ stepRate N (trialProbability b f u hm c P h test) test).Good b C κ S R := by
  intro test
  have hNK : N ≤ b.K := by have := hroom.small; omega
  have hNg : N ≤ b.g := by have := hroom.small; omega
  refine ⟨?_, sup_norms b hm f f' hf' u u' hcut hroom hM' c P R hh hχ hE hE' ht hEt |>.trans hnorm,
    ?_, ?_, fun j => ⟨rfl, rfl, rfl⟩, ?_, stop_fields_room b hm c P R χ stepRate _ test hκ hfr⟩
  · change ((2 * N + 1 : ℕ) : ℝ) ≤ C * R
    push_cast; exact hcount
  · refine (dis_norms b hm f' hf' u' hNM c P R χ _ (E := 128 * E) ?_ ht hEt).trans hnorm
    have h0 : 0 ≤ E := (expect_nonneg fun o _ => by positivity).trans hE
    linarith
  · intro j X
    have hp := trial_probability_mem b hm f u c P hh test ((j : ℤ) - N) X
    have hs := step_rate_mem ((j : ℤ) - N)
    have hx := hχ (((j : ℤ) - N : ℤ) / R)
    have hy := hχ (score c X / P)
    constructor
    · change |χ ((((j : ℤ) - N : ℤ) : ℝ) / R) * (χ (score c X / P) *
        (trialProbability b f u hm c P h test ((j : ℤ) - N) X - stepRate ((j : ℤ) - N)))| ≤ 1
      have hv : |trialProbability b f u hm c P h test ((j : ℤ) - N) X - stepRate ((j : ℤ) - N)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hs.1, hs.2]
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact mul_le_one₀ hx.2 (mul_nonneg hy.1 (abs_nonneg _)) (mul_le_one₀ hy.2 (abs_nonneg _) hv)
    · dsimp only [stopFields]
      rw [abs_le]; split_ifs <;> constructor <;> linarith [hs.1, hs.2]
  · intro j
    have hj : (j : ℕ) < 2 * N + 1 := j.isLt
    change ((b.K : ℤ) + ((j : ℤ) - N)).toNat ≤ 2 * b.K ∧ ((b.g : ℤ) - ((j : ℤ) - N)).toNat ≤ 2 * b.g
    omega

end WindowLong
