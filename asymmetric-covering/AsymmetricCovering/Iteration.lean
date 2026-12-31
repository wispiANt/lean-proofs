module
public import AsymmetricCovering.BaseLabels
public import AsymmetricCovering.Compression
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stopping time independent of the multiplicity b. -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Filter Topology
noncomputable section

/-- Specialization of (5.32) to identical cube factors. -/
def Step (Q J K : ℕ) (η α : ℝ) : Prop :=
  ∀ (n L : ℕ), 0 < L → ∀ τ : ℝ, 0 < τ → τ ≤ 1-η →
    Attains Q n L (τ * (Q-1:ℝ) * L) →
    Attains Q (J*n) (K*L) ((τ - η/(Q-1:ℝ)*α) * (J * (Q-1:ℝ) * L))

def Invariant (Q d l : ℕ) (η : ℝ) :=
  ∀ b : ℕ, 0 < b → Attains Q (2*d*b) (l*b) ((1-2*η)*(d*b) + η*(l*b))

theorem weaken {Q n L : ℕ} {u v : ℝ} (h : Attains Q n L u) (hle : v ≤ u) :
    Attains Q n L v := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,(mul_le_mul_of_nonneg_right hle (by positivity)).trans hf⟩

theorem start {Q : ℕ} (hq : 3 ≤ Q) {η : ℝ} (he : 0 < η) : Invariant Q 1 1 η := by
  intro b hb
  rw [mul_one,one_mul]
  apply weaken (base hq hb)
  push_cast
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) b)]

variable {Q J K d l : ℕ} {η α : ℝ}
theorem advance (hq : 3 ≤ Q) (he : 0 < η) (hu : η < 1/4)
    (hk : (K:ℝ) ≤ (1-α)*J) (hstep : Step Q J K η α)
    (hd : 0 < d) (hl : 0 < l)
    (h : Invariant Q d l η) (hgo : (d:ℝ) < (Q-1:ℝ)*l) :
    Invariant Q (J*d) (K*l) η := by
  have hT : 1 ≤ (Q:ℝ)-1 := by
    have : (3:ℝ) ≤ Q := by exact_mod_cast hq
    linarith
  have hT' : 0 < (Q:ℝ)-1 := by linarith
  have ha : 0 < 1-2*η := by linarith
  let τ := ((1-2*η)*d+η*l)/((Q-1:ℝ)*l)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1-η := by
    apply (div_le_iff₀ (by positivity : 0 < (Q-1:ℝ)*l)).mpr
    nlinarith [mul_lt_mul_of_pos_left hgo ha,
      mul_le_mul_of_nonneg_right hT (show 0 ≤ η*l by positivity)]
  intro b hb
  have hs : τ * (Q-1:ℝ) * (↑(l*b : ℕ):ℝ) = (1-2*η)*(d*b:ℝ) + η*(l*b:ℝ) := by
    unfold τ
    push_cast
    field_simp
  have h0 := h b hb
  rw [← hs] at h0
  have h1 := hstep _ _ (Nat.mul_pos hl hb) τ ht ht' h0
  rw [show J*(2*d*b) = 2*(J*d)*b by ring,← Nat.mul_assoc K] at h1
  apply weaken h1
  have hσ : η / (Q-1:ℝ) * (Q-1:ℝ) = η := div_mul_cancel₀ _ hT'.ne'
  have hh := preserve_yield (1-2*η) (d*b) (η/(Q-1:ℝ)) α J K (Q-1:ℝ) (↑(l*b : ℕ))
    τ _ (by rw [hσ]; positivity) (by positivity) hk (by rw [hσ,hs]; push_cast; exact le_rfl) le_rfl
  rw [hσ] at hh
  push_cast at hh ⊢
  convert hh using 1
  ring

theorem stop (hq : 3 ≤ Q) (he : 0 < η) (hu : η < 1/4)
    (hj : 0 < J) (hk : 0 < K) (hα : 0 < α) (hc : (K:ℝ) ≤ (1-α)*J)
    (hstep : Step Q J K η α) :
    ∃ d l : ℕ, 0 < d ∧ 0 < l ∧ Invariant Q d l η ∧ (Q-1:ℝ)*l ≤ d := by
  have hk' : (K:ℝ)/J < 1 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<J)]
    nlinarith [mul_pos hα (show (0:ℝ)<J by positivity)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hk').const_mul ((Q:ℝ)-1)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at hn
  have hi (k : ℕ) : (∃ d l : ℕ, 0 < d ∧ 0 < l ∧ Invariant Q d l η ∧ (Q-1:ℝ)*l ≤ d)
      ∨ Invariant Q (J^k) (K^k) η := by
    induction k with
    | zero => exact Or.inr (by simpa using start hq he)
    | succ k ih =>
      rcases ih with h|h
      · exact Or.inl h
      by_cases g : (Q-1:ℝ)*↑(K^k) ≤ ↑(J^k)
      · exact Or.inl ⟨_,_,pow_pos hj _,pow_pos hk _,h,g⟩
      rw [pow_succ',pow_succ']
      exact Or.inr (advance hq he hu hc hstep (pow_pos hj _) (pow_pos hk _) h (lt_of_not_ge g))
  rcases hi n with h|h
  · exact h
  exact ⟨_,_,pow_pos hj _,pow_pos hk _,h,by push_cast; exact hn.le⟩

end
end AsymmetricCovering.Labeling
